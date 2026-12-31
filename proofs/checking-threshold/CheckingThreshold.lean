/-
Checking at use and the growth of sound knowledge.

Model. Node 0 exists and has no flaw. Node n = 1, 2, ..., N makes k draws ("slots"), independent
and uniform on {0, ..., n-1}. For each slot, independently with probability d, the author checks the
drawn node, and a flaw of that node is repaired for good. Node n itself is flawed with probability
eps. A node is sound at time N if neither it nor any node it reaches through draws is flawed.

The expectation `Ex` below is the finite weighted sum over all draws, check coins and flaw coins
up to time N, so no measure theory is needed.

Main results (`checking_threshold`): for k >= 2 and 0 < eps < 1, the expected number of sound nodes
grows at least linearly in N if d > 1 - 1/k, and is o(N) if d < 1 - 1/k.
-/
import Mathlib

open Finset Filter Real
open scoped Topology BigOperators

namespace CheckingThreshold

/-! ## The model -/

/-- Draws up to time `N`: node `j+1` (for `j : Fin N`) has `k` slots, each naming a node `≤ j`. -/
abbrev Par (k N : ℕ) := (j : Fin N) → Fin k → Fin (j.val + 1)
/-- Check coins, one per slot. -/
abbrev Chk (k N : ℕ) := Fin N → Fin k → Bool
/-- Flaw coins, one per node `1..N`. -/
abbrev Flw (N : ℕ) := Fin N → Bool

variable {k N : ℕ}

/-- `reach g m n`: node `n` is `m`, or one of its draws reaches `m`. -/
def reach (g : Par k N) (m : ℕ) (n : ℕ) : Bool :=
  decide (n = m) ||
    (if h : 0 < n ∧ n - 1 < N then
      decide (∃ i : Fin k, reach g m (g ⟨n - 1, h.2⟩ i).val = true)
    else false)
termination_by n
decreasing_by
  all_goals
    have := Fin.isLt (g ⟨n - 1, h.2⟩ (by assumption))
    simp only at this
    omega

/-- Node `m` is flawed at time `N`: born flawed, and no slot that drew it checked. -/
def flawed (g : Par k N) (c : Chk k N) (f : Flw N) (m : ℕ) : Prop :=
  (∃ j : Fin N, j.val + 1 = m ∧ f j = true) ∧ ∀ j i, (g j i).val = m → c j i = false

/-- Node `n` is sound at time `N`. -/
def sound (g : Par k N) (c : Chk k N) (f : Flw N) (n : ℕ) : Prop :=
  ∀ m, reach g m n = true → ¬ flawed g c f m

def bw (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- Probability of one outcome. -/
noncomputable def weight (d e : ℝ) (g : Par k N) (c : Chk k N) (f : Flw N) : ℝ :=
  (∏ j : Fin N, ∏ _i : Fin k, ((j.val : ℝ) + 1)⁻¹) * (∏ j, ∏ i, bw d (c j i)) * ∏ j, bw e (f j)

/-- Expectation at horizon `N`. -/
noncomputable def Ex (k N : ℕ) (d e : ℝ) (F : Par k N → Chk k N → Flw N → ℝ) : ℝ :=
  ∑ g : Par k N, ∑ c : Chk k N, ∑ f : Flw N, weight d e g c f * F g c f

open Classical in
/-- The number `S_N` of sound nodes among `0..N` at time `N`. -/
noncomputable def soundCount (g : Par k N) (c : Chk k N) (f : Flw N) : ℝ :=
  ∑ n ∈ range (N + 1), if sound g c f n then 1 else 0

/-- Expected number of sound nodes at time `N`. -/
noncomputable def ES (k N : ℕ) (d e : ℝ) : ℝ := Ex k N d e soundCount

/-! ## Elementary facts on `reach` -/

lemma reach_self (g : Par k N) (m : ℕ) : reach g m m = true := by
  rw [reach]; simp

lemma reach_le (g : Par k N) (m : ℕ) : ∀ n, reach g m n = true → m ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h
    rw [reach] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · omega
    · split at h
      · rename_i hn
        simp only [decide_eq_true_eq] at h
        obtain ⟨i, hi⟩ := h
        have hlt := (g ⟨n - 1, hn.2⟩ i).isLt
        simp only at hlt
        have := ih _ (by omega) hi
        omega
      · simp at h

lemma reach_of_lt (g : Par k N) {m n : ℕ} (h : n < m) : reach g m n = false := by
  by_contra hc
  have := reach_le g m n (by simpa using hc)
  omega

/-! ## The law of the draws given that `m` is flawed -/

/-- Probability that slot of node `j+1` names `v`, given that node `m` is flawed at the end. -/
noncomputable def q (d : ℝ) (m j v : ℕ) : ℝ :=
  if m ≤ j then (if v = m then 1 - d else 1) / ((j : ℝ) + 1 - d) else ((j : ℝ) + 1)⁻¹

noncomputable def qrow (k : ℕ) (d : ℝ) (m j : ℕ) (r : Fin k → Fin (j + 1)) : ℝ :=
  ∏ i, q d m j (r i).val

noncomputable def qw (d : ℝ) (m : ℕ) (g : Par k N) : ℝ := ∏ j : Fin N, qrow k d m j.val (g j)

/-- Expectation of a function of the draws, given that node `m` is flawed. -/
noncomputable def Pm (k N : ℕ) (d : ℝ) (m : ℕ) (F : Par k N → ℝ) : ℝ :=
  ∑ g : Par k N, qw d m g * F g

/-- `Q(m,N)`. -/
noncomputable def Qm (k N : ℕ) (d : ℝ) (m : ℕ) : ℝ :=
  ∏ j : Fin N, if m ≤ j.val then (1 - d / ((j.val : ℝ) + 1)) ^ k else 1

lemma den_pos {d : ℝ} (hd : d ≤ 1) {j : ℕ} (hj : 1 ≤ j) : 0 < (j : ℝ) + 1 - d := by
  have : (1 : ℝ) ≤ j := by exact_mod_cast hj
  linarith

lemma q_nonneg {d : ℝ} (hd : d ≤ 1) {m : ℕ} (hm : 1 ≤ m) (j v : ℕ) : 0 ≤ q d m j v := by
  unfold q
  split
  · rename_i h
    have := den_pos hd (le_trans hm h)
    apply div_nonneg _ this.le
    split <;> linarith
  · positivity

lemma qw_nonneg {d : ℝ} (hd : d ≤ 1) {m : ℕ} (hm : 1 ≤ m) (g : Par k N) : 0 ≤ qw d m g :=
  prod_nonneg fun _ _ => prod_nonneg fun _ _ => q_nonneg hd hm _ _

lemma sum_q {d : ℝ} (hd : d ≤ 1) {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    ∑ v : Fin (j + 1), q d m j v.val = 1 := by
  by_cases h : m ≤ j
  · have hden := (den_pos hd (le_trans hm h)).ne'
    have hmem : (⟨m, by omega⟩ : Fin (j + 1)) ∈ (univ : Finset (Fin (j + 1))) := mem_univ _
    have : ∀ v : Fin (j + 1), q d m j v.val =
        (1 - (if v = ⟨m, by omega⟩ then d else 0)) / ((j : ℝ) + 1 - d) := by
      intro v
      unfold q
      rw [if_pos h]
      by_cases hv : v.val = m
      · have : v = ⟨m, by omega⟩ := Fin.ext hv
        simp [this]
      · have : v ≠ ⟨m, by omega⟩ := fun hc => hv (by rw [hc])
        simp [this, hv]
    simp_rw [this]
    rw [← sum_div, sum_sub_distrib, sum_ite_eq' univ, if_pos hmem]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    exact div_self hden
  · simp only [q, if_neg h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)

lemma sum_qrow {d : ℝ} (hd : d ≤ 1) {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    ∑ r : Fin k → Fin (j + 1), qrow k d m j r = 1 := by
  unfold qrow
  rw [← Fintype.prod_sum (fun (_ : Fin k) (v : Fin (j + 1)) => q d m j v.val)]
  simp [sum_q hd hm]

lemma sum_qw {d : ℝ} (hd : d ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    ∑ g : Par k N, qw d m g = 1 := by
  unfold qw
  rw [← Fintype.prod_sum (fun (j : Fin N) (r : Fin k → Fin (j.val + 1)) => qrow k d m j.val r)]
  simp [sum_qrow hd hm]

/-! ## Summing out the coins -/

lemma sum_bw (p : ℝ) : ∑ b : Bool, bw p b = 1 := by simp [bw]

lemma sum_coins_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ι → Bool → ℝ) :
    ∑ f : ι → Bool, ∏ i, F i (f i) = ∏ i, ∑ b, F i b :=
  (Fintype.prod_sum F).symm

lemma sum_chk_prod (F : Fin N → Fin k → Bool → ℝ) :
    ∑ c : Chk k N, ∏ j, ∏ i, F j i (c j i) = ∏ j, ∏ i, ∑ b, F j i b := by
  rw [← Fintype.prod_sum (fun (j : Fin N) (r : Fin k → Bool) => ∏ i, F j i (r i))]
  exact prod_congr rfl fun j _ => (Fintype.prod_sum (fun i b => F j i b)).symm

lemma gw_prod {d : ℝ} (hd : d ≤ 1) {m : ℕ} (hm : 1 ≤ m) (g : Par k N) :
    (∏ j : Fin N, ∏ _i : Fin k, ((j.val : ℝ) + 1)⁻¹)
      * (∏ j, ∏ i, (if (g j i).val = m then 1 - d else 1)) = Qm k N d m * qw d m g := by
  unfold Qm qw qrow
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [← prod_mul_distrib]
  by_cases h : m ≤ j.val
  · rw [if_pos h]
    have hj1 : (0:ℝ) < (j.val : ℝ) + 1 := by positivity
    have hden := (den_pos hd (le_trans hm h)).ne'
    have : (1 - d / ((j.val : ℝ) + 1)) ^ k = ∏ _i : Fin k, (1 - d / ((j.val : ℝ) + 1)) := by
      simp
    rw [this, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    unfold q
    rw [if_pos h]
    field_simp
  · rw [if_neg h, one_mul]
    refine prod_congr rfl fun i _ => ?_
    have : (g j i).val ≠ m := by
      have := (g j i).isLt
      omega
    unfold q
    rw [if_neg h, if_neg this, mul_one]

open Classical in
lemma coins_flawed {d e : ℝ} (hd : d ≤ 1) {m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) (g : Par k N) :
    ∑ c : Chk k N, ∑ f : Flw N, weight d e g c f * (if flawed g c f m then 1 else 0)
      = e * Qm k N d m * qw d m g := by
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin N, j0.val + 1 = m := ⟨⟨m - 1, by omega⟩, by simp; omega⟩
  have hex : ∀ f : Flw N, (∃ j : Fin N, j.val + 1 = m ∧ f j = true) ↔ f j0 = true := by
    intro f
    constructor
    · rintro ⟨j, hj, h⟩
      have : j = j0 := Fin.ext (by omega)
      rwa [this] at h
    · exact fun h => ⟨j0, hj0, h⟩
  have hind : ∀ (c : Chk k N) (f : Flw N), (if flawed g c f m then (1:ℝ) else 0)
      = (∏ j, if j = j0 then (if f j then 1 else 0) else 1)
        * ∏ j, ∏ i, (if (g j i).val = m then (if c j i then 0 else 1) else 1) := by
    intro c f
    rw [prod_ite_eq' univ j0, if_pos (mem_univ _)]
    unfold flawed
    rw [hex f]
    by_cases hf : f j0 = true
    · by_cases hc : ∀ j i, (g j i).val = m → c j i = false
      · rw [if_pos ⟨hf, hc⟩, if_pos hf, one_mul]
        refine (prod_eq_one fun j _ => prod_eq_one fun i _ => ?_).symm
        by_cases h : (g j i).val = m
        · simp [h, hc j i h]
        · simp [h]
      · rw [if_neg (fun h => hc h.2)]
        push Not at hc
        obtain ⟨j, i, h1, h2⟩ := hc
        have : (∏ j, ∏ i, (if (g j i).val = m then (if c j i then (0:ℝ) else 1) else 1)) = 0 := by
          apply prod_eq_zero (mem_univ j)
          apply prod_eq_zero (mem_univ i)
          simp [h1, h2]
        rw [this, mul_zero]
    · rw [if_neg (fun h => hf h.1), if_neg hf, zero_mul]
  have key : ∀ (c : Chk k N) (f : Flw N), weight d e g c f * (if flawed g c f m then 1 else 0)
      = (∏ j : Fin N, ∏ _i : Fin k, ((j.val : ℝ) + 1)⁻¹)
        * (∏ j, ∏ i, bw d (c j i) * (if (g j i).val = m then (if c j i then 0 else 1) else 1))
        * ∏ j, bw e (f j) * (if j = j0 then (if f j then 1 else 0) else 1) := by
    intro c f
    rw [hind]
    unfold weight
    simp only [prod_mul_distrib]
    ring
  simp_rw [key, ← mul_sum, ← sum_mul, ← mul_sum]
  rw [sum_chk_prod (fun j i b => bw d b * (if (g j i).val = m then (if b then 0 else 1) else 1)),
    sum_coins_prod (fun j b => bw e b * (if j = j0 then (if b then 1 else 0) else 1))]
  have h1 : ∀ j : Fin N, ∑ b : Bool, bw e b * (if j = j0 then (if b then 1 else 0) else 1)
      = if j = j0 then e else 1 := by
    intro j
    by_cases h : j = j0 <;> simp [h, bw]
  have h2 : ∀ (j : Fin N) (i : Fin k),
      ∑ b : Bool, bw d b * (if (g j i).val = m then (if b then 0 else 1) else 1)
      = if (g j i).val = m then 1 - d else 1 := by
    intro j i
    by_cases h : (g j i).val = m <;> simp [h, bw]
  simp_rw [h1, h2]
  rw [prod_ite_eq' univ j0, if_pos (mem_univ _)]
  have h3 := gw_prod (N := N) (k := k) hd hm g
  calc _ = e * ((∏ j : Fin N, ∏ _i : Fin k, ((j.val : ℝ) + 1)⁻¹)
          * (∏ j, ∏ i, (if (g j i).val = m then 1 - d else 1))) := by ring
    _ = _ := by rw [h3]; ring

open Classical in
/-- `P(m flawed and F) = eps Q(m,N) E[F | m flawed]`. -/
lemma Ex_flawed {d e : ℝ} (hd : d ≤ 1) {m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) (F : Par k N → ℝ) :
    Ex k N d e (fun g c f => (if flawed g c f m then 1 else 0) * F g)
      = e * Qm k N d m * Pm k N d m F := by
  unfold Ex Pm
  rw [mul_sum]
  refine sum_congr rfl fun g _ => ?_
  have : ∀ c : Chk k N, ∑ f : Flw N, weight d e g c f * ((if flawed g c f m then 1 else 0) * F g)
      = (∑ f : Flw N, weight d e g c f * (if flawed g c f m then 1 else 0)) * F g := by
    intro c
    rw [sum_mul]
    exact sum_congr rfl fun f _ => by ring
  simp_rw [this]
  rw [← sum_mul, coins_flawed hd hm hmN]
  ring

/-! ## The chain: number of nodes that reach `m` -/

def snocP (g : Par k N) (r : Fin k → Fin (N + 1)) : Par k (N + 1) :=
  Fin.snoc (α := fun j : Fin (N + 1) => Fin k → Fin (j.val + 1)) g r

lemma snocP_castSucc (g : Par k N) (r : Fin k → Fin (N + 1)) (j : Fin N) :
    snocP g r j.castSucc = g j :=
  Fin.snoc_castSucc (α := fun j : Fin (N + 1) => Fin k → Fin (j.val + 1)) r g j

lemma snocP_last (g : Par k N) (r : Fin k → Fin (N + 1)) : snocP g r (Fin.last N) = r :=
  Fin.snoc_last (α := fun j : Fin (N + 1) => Fin k → Fin (j.val + 1)) r g

lemma sum_snocP (F : Par k (N + 1) → ℝ) :
    ∑ g, F g = ∑ g : Par k N, ∑ r : Fin k → Fin (N + 1), F (snocP g r) := by
  rw [← (Fin.snocEquiv (fun j : Fin (N + 1) => Fin k → Fin (j.val + 1))).sum_comp F,
    Fintype.sum_prod_type, sum_comm]
  rfl

lemma qw_snocP (d : ℝ) (m : ℕ) (g : Par k N) (r : Fin k → Fin (N + 1)) :
    qw d m (snocP g r) = qw d m g * qrow k d m N r := by
  unfold qw
  rw [Fin.prod_univ_castSucc]
  congr 1
  · exact prod_congr rfl fun j _ => by rw [snocP_castSucc]; rfl
  · rw [snocP_last]; rfl

lemma reach_snocP (g : Par k N) (r : Fin k → Fin (N + 1)) (m : ℕ) :
    ∀ n, n ≤ N → reach (snocP g r) m n = reach g m n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [reach, reach.eq_def g]
    congr 1
    by_cases h : 0 < n
    · have h1 : 0 < n ∧ n - 1 < N + 1 := ⟨h, by omega⟩
      have h2 : 0 < n ∧ n - 1 < N := ⟨h, by omega⟩
      rw [dif_pos h1, dif_pos h2]
      have hj : (⟨n - 1, h1.2⟩ : Fin (N + 1)) = (⟨n - 1, h2.2⟩ : Fin N).castSucc := rfl
      have hrow : snocP g r ⟨n - 1, h1.2⟩ = g ⟨n - 1, h2.2⟩ := by
        exact snocP_castSucc g r ⟨n - 1, h2.2⟩
      congr 1
      apply propext
      refine exists_congr fun i => ?_
      have hv : (snocP g r ⟨n - 1, h1.2⟩ i).val = (g ⟨n - 1, h2.2⟩ i).val :=
        congrArg Fin.val (congrFun hrow i)
      rw [hv]
      have hlt := (g ⟨n - 1, h2.2⟩ i).isLt
      simp only at hlt
      rw [ih _ (by omega) (by omega)]
    · rw [dif_neg (fun hc => h hc.1), dif_neg (fun hc => h hc.1)]

lemma reach_snocP_last (g : Par k N) (r : Fin k → Fin (N + 1)) {m : ℕ} (hm : m ≤ N) :
    reach (snocP g r) m (N + 1) = decide (∃ i, reach g m (r i).val = true) := by
  rw [reach]
  have h : 0 < N + 1 ∧ N + 1 - 1 < N + 1 := ⟨by omega, by omega⟩
  rw [dif_pos h]
  have hne : ¬ (N + 1 = m) := by omega
  simp only [hne, decide_false, Bool.false_or]
  have hrow : snocP g r ⟨N + 1 - 1, h.2⟩ = fun i => r i := by
    exact snocP_last g r
  congr 1
  rw [hrow]
  apply propext
  refine exists_congr fun i => ?_
  have := (r i).isLt
  rw [reach_snocP g r m _ (by omega)]

/-- Number of nodes up to `n` that reach `m`. -/
def Xc (g : Par k N) (m n : ℕ) : ℕ := ∑ v ∈ range (n + 1), if reach g m v then 1 else 0

lemma Xc_self (g : Par k N) (m : ℕ) : Xc g m m = 1 := by
  unfold Xc
  rw [sum_range_succ, if_pos (reach_self g m), sum_eq_zero, zero_add]
  intro v hv
  rw [reach_of_lt g (mem_range.1 hv)]
  rfl

lemma Xc_snocP (g : Par k N) (r : Fin k → Fin (N + 1)) (m n : ℕ) (hn : n ≤ N) :
    Xc (snocP g r) m n = Xc g m n := by
  unfold Xc
  refine sum_congr rfl fun v hv => ?_
  rw [mem_range] at hv
  rw [reach_snocP g r m v (by omega)]

/-- `p_t = (X - d)/(t + 1 - d)`. -/
noncomputable def pp (d : ℝ) (t X : ℕ) : ℝ := ((X : ℝ) - d) / ((t : ℝ) + 1 - d)

/-- Probability that the next node reaches `m`. -/
noncomputable def HH (k : ℕ) (d : ℝ) (t X : ℕ) : ℝ := 1 - (1 - pp d t X) ^ k

/-- One step of the chain. -/
noncomputable def T1 (k : ℕ) (d : ℝ) (t : ℕ) (f : ℕ → ℝ) (X : ℕ) : ℝ :=
  HH k d t X * f (X + 1) + (1 - HH k d t X) * f X

/-- `n` steps of the chain from time `t`. -/
noncomputable def Ev (k : ℕ) (d : ℝ) : ℕ → ℕ → (ℕ → ℝ) → ℕ → ℝ
  | _, 0, f => f
  | t, n + 1, f => T1 k d t (Ev k d (t + 1) n f)

lemma Ev_add (d : ℝ) (t a b : ℕ) (f : ℕ → ℝ) :
    Ev k d t (a + b) f = Ev k d t a (Ev k d (t + a) b f) := by
  induction a generalizing t with
  | zero => simp [Ev]
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    have h2 : t + (a + 1) = t + 1 + a := by omega
    rw [h1, h2]
    simp only [Ev]
    rw [ih]

lemma row_step {d : ℝ} (hd : d ≤ 1) {m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) (g : Par k N)
    (φ : ℕ → ℝ) :
    ∑ r : Fin k → Fin (N + 1), qrow k d m N r *
        φ (Xc g m N + if (∃ i, reach g m (r i).val = true) then 1 else 0)
      = T1 k d N φ (Xc g m N) := by
  set X := Xc g m N with hX
  have hmiss : ∑ v : Fin (N + 1), (if reach g m v.val then 0 else q d m N v.val)
      = 1 - pp d N X := by
    have hden := (den_pos hd (le_trans hm hmN)).ne'
    have hsplit : ∀ v : Fin (N + 1), (if reach g m v.val then 0 else q d m N v.val)
        = q d m N v.val - (if reach g m v.val then q d m N v.val else 0) := by
      intro v; split <;> ring
    have hhit : ∑ v : Fin (N + 1), (if reach g m v.val then q d m N v.val else 0)
        = pp d N X := by
      have hterm : ∀ v : Fin (N + 1), (if reach g m v.val then q d m N v.val else 0)
          = ((if reach g m v.val then (1:ℝ) else 0) - (if v = ⟨m, by omega⟩ then d else 0))
            / ((N : ℝ) + 1 - d) := by
        intro v
        by_cases hv : v = ⟨m, by omega⟩
        · subst hv
          simp [reach_self, q, hmN]
        · have : v.val ≠ m := fun hc => hv (Fin.ext hc)
          simp only [hv, if_false, sub_zero]
          split
          · simp [q, hmN, this]
          · simp
      simp_rw [hterm]
      rw [← sum_div, sum_sub_distrib, sum_ite_eq' univ, if_pos (mem_univ _)]
      unfold pp
      congr 2
      rw [hX]
      unfold Xc
      rw [Fin.sum_univ_eq_sum_range (fun v => if reach g m v then (1:ℝ) else 0) (N + 1)]
      push_cast
      rfl
    simp_rw [hsplit]
    rw [sum_sub_distrib, sum_q hd hm, hhit]
  have hnone : ∑ r : Fin k → Fin (N + 1), (if (∃ i, reach g m (r i).val = true) then 0
      else qrow k d m N r) = (1 - pp d N X) ^ k := by
    have : ∀ r : Fin k → Fin (N + 1), (if (∃ i, reach g m (r i).val = true) then 0
        else qrow k d m N r)
        = ∏ i, (if reach g m (r i).val then 0 else q d m N (r i).val) := by
      intro r
      split
      · rename_i h
        obtain ⟨i, hi⟩ := h
        exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm
      · rename_i h
        push Not at h
        unfold qrow
        exact prod_congr rfl fun i _ => by rw [if_neg (h i)]
    simp_rw [this]
    rw [← Fintype.prod_sum (fun (_ : Fin k) (v : Fin (N + 1)) =>
      (if reach g m v.val then 0 else q d m N v.val))]
    simp [hmiss]
  have hsum : ∀ r : Fin k → Fin (N + 1), qrow k d m N r *
      φ (X + if (∃ i, reach g m (r i).val = true) then 1 else 0)
      = qrow k d m N r * φ (X + 1)
        + (if (∃ i, reach g m (r i).val = true) then 0 else qrow k d m N r)
          * (φ X - φ (X + 1)) := by
    intro r
    split
    · ring
    · simp; ring
  simp_rw [hsum]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_qrow hd hm, hnone]
  unfold T1 HH
  ring

lemma Pm_succ_X {d : ℝ} (hd : d ≤ 1) {m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) (φ : ℕ → ℝ) :
    Pm k (N + 1) d m (fun g => φ (Xc g m (N + 1)))
      = Pm k N d m (fun g => T1 k d N φ (Xc g m N)) := by
  unfold Pm
  rw [sum_snocP]
  refine sum_congr rfl fun g _ => ?_
  beta_reduce
  rw [← row_step hd hm hmN g φ, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [qw_snocP]
  have : Xc (snocP g r) m (N + 1)
      = Xc g m N + if (∃ i, reach g m (r i).val = true) then 1 else 0 := by
    have h1 : Xc (snocP g r) m (N + 1)
        = Xc (snocP g r) m N + if reach (snocP g r) m (N + 1) then 1 else 0 := by
      unfold Xc; rw [sum_range_succ]
    rw [h1, Xc_snocP g r m N le_rfl, reach_snocP_last g r hmN]
    by_cases h : ∃ i, reach g m (r i).val = true
    · rw [if_pos (by simpa using h), if_pos h]
    · rw [if_neg (by simpa using h), if_neg h]
  rw [this]
  ring

/-- The number of nodes reaching `m` is the chain started at `1`. -/
lemma Pm_X {d : ℝ} (hd : d ≤ 1) {m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) (φ : ℕ → ℝ) :
    Pm k N d m (fun g => φ (Xc g m N)) = Ev k d m (N - m) φ 1 := by
  induction N, hmN using Nat.le_induction generalizing φ with
  | base =>
    unfold Pm
    simp_rw [Xc_self]
    rw [← sum_mul, sum_qw hd hm, Nat.sub_self]
    simp [Ev]
  | succ N hN ih =>
    rw [Pm_succ_X hd hm hN, ih]
    have h1 : N + 1 - m = (N - m) + 1 := by omega
    have h2 : m + (N - m) = N := by omega
    rw [h1, Ev_add, h2]
    rfl

/-- A function of the draws of nodes `≤ n` has the same conditional mean at horizon `N ≥ n`. -/
lemma Pm_reach_horizon {d : ℝ} (hd : d ≤ 1) {m n : ℕ} (hm : 1 ≤ m) (hnN : n ≤ N)
    (F : Bool → ℝ) :
    Pm k N d m (fun g => F (reach g m n)) = Pm k n d m (fun g => F (reach g m n)) := by
  induction N, hnN using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    rw [← ih]
    unfold Pm
    rw [sum_snocP]
    refine sum_congr rfl fun g _ => ?_
    have : ∀ r : Fin k → Fin (N + 1), qw d m (snocP g r) * F (reach (snocP g r) m n)
        = qrow k d m N r * (qw d m g * F (reach g m n)) := by
      intro r
      rw [qw_snocP, reach_snocP g r m n hN]
      ring
    simp_rw [this]
    rw [← sum_mul, sum_qrow hd hm, one_mul]

/-- `P(n does not reach m | m flawed)` as a chain expectation. -/
lemma Pm_notReach {d : ℝ} (hd : d ≤ 1) {m t : ℕ} (hm : 1 ≤ m) (hmt : m ≤ t) :
    Pm k (t + 1) d m (fun g => if reach g m (t + 1) then 0 else 1)
      = Ev k d m (t - m) (fun X => (1 - pp d t X) ^ k) 1 := by
  rw [← Pm_X hd hm hmt]
  unfold Pm
  rw [sum_snocP]
  refine sum_congr rfl fun g _ => ?_
  have h := row_step hd hm hmt g (fun Y => if Y = Xc g m t then (1:ℝ) else 0)
  have h2 : T1 k d t (fun Y => if Y = Xc g m t then (1:ℝ) else 0) (Xc g m t)
      = (1 - pp d t (Xc g m t)) ^ k := by
    unfold T1 HH
    simp
  rw [h2] at h
  beta_reduce
  rw [← h, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [qw_snocP, reach_snocP_last g r hmt]
  by_cases hex : ∃ i, reach g m (r i).val = true
  · simp [hex]
  · simp [hex]

/-! ## Order properties of the chain -/

lemma pp_mem {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) {t X : ℕ} (hX : 1 ≤ X) (hXt : X ≤ t) :
    0 < pp d t X ∧ pp d t X < 1 := by
  have h1 : (1:ℝ) ≤ X := by exact_mod_cast hX
  have h2 : (X:ℝ) ≤ t := by exact_mod_cast hXt
  have hb : 0 < (t:ℝ) + 1 - d := by linarith
  unfold pp
  constructor
  · apply div_pos _ hb; linarith
  · rw [div_lt_one hb]; linarith

lemma HH_mem {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) {t X : ℕ} (hX : 1 ≤ X) (hXt : X ≤ t) :
    0 ≤ HH k d t X ∧ HH k d t X ≤ 1 := by
  obtain ⟨h1, h2⟩ := pp_mem hd0 hd1 hX hXt
  have h3 : 0 ≤ (1 - pp d t X) ^ k := pow_nonneg (by linarith) k
  have h4 : (1 - pp d t X) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  unfold HH
  constructor <;> linarith

lemma T1_mono {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) {t X : ℕ} (hX : 1 ≤ X) (hXt : X ≤ t)
    {f g : ℕ → ℝ} (h1 : f (X + 1) ≤ g (X + 1)) (h2 : f X ≤ g X) :
    T1 k d t f X ≤ T1 k d t g X := by
  obtain ⟨a, b⟩ := HH_mem (k := k) hd0 hd1 hX hXt
  unfold T1
  exact add_le_add (mul_le_mul_of_nonneg_left h1 a)
    (mul_le_mul_of_nonneg_left h2 (by linarith))

lemma Ev_mono {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (n : ℕ) :
    ∀ (t X : ℕ) (f g : ℕ → ℝ), 1 ≤ X → X ≤ t →
      (∀ Y, X ≤ Y → Y ≤ t + n → f Y ≤ g Y) → Ev k d t n f X ≤ Ev k d t n g X := by
  induction n with
  | zero => intro t X f g _ hXt h; exact h X le_rfl (by omega)
  | succ n ih =>
    intro t X f g hX hXt h
    simp only [Ev]
    apply T1_mono hd0 hd1 hX hXt
    · exact ih _ _ _ _ (by omega) (by omega) fun Y hY hY' => h Y (by omega) (by omega)
    · exact ih _ _ _ _ hX (by omega) fun Y hY hY' => h Y hY (by omega)

lemma T1_add (d : ℝ) (t : ℕ) (f g : ℕ → ℝ) (X : ℕ) :
    T1 k d t (fun Y => f Y + g Y) X = T1 k d t f X + T1 k d t g X := by
  unfold T1; ring

lemma T1_const_mul (d : ℝ) (t : ℕ) (c : ℝ) (f : ℕ → ℝ) (X : ℕ) :
    T1 k d t (fun Y => c * f Y) X = c * T1 k d t f X := by
  unfold T1; ring

lemma T1_const (d : ℝ) (t : ℕ) (c : ℝ) (X : ℕ) : T1 k d t (fun _ => c) X = c := by
  unfold T1; ring

lemma Ev_const (d : ℝ) (c : ℝ) (n : ℕ) : ∀ t X, Ev k d t n (fun _ => c) X = c := by
  induction n with
  | zero => intro t X; rfl
  | succ n ih =>
    intro t X
    simp only [Ev]
    have : Ev k d (t + 1) n (fun _ => c) = fun _ => c := funext fun Y => ih _ _
    rw [this, T1_const]

lemma Ev_add_fun (d : ℝ) (n : ℕ) : ∀ t (f g : ℕ → ℝ) X,
    Ev k d t n (fun Y => f Y + g Y) X = Ev k d t n f X + Ev k d t n g X := by
  induction n with
  | zero => intro t f g X; rfl
  | succ n ih =>
    intro t f g X
    simp only [Ev]
    have : Ev k d (t + 1) n (fun Y => f Y + g Y)
        = fun Y => Ev k d (t + 1) n f Y + Ev k d (t + 1) n g Y := funext fun Y => ih _ _ _ _
    rw [this, T1_add]

lemma Ev_const_mul (d c : ℝ) (n : ℕ) : ∀ t (f : ℕ → ℝ) X,
    Ev k d t n (fun Y => c * f Y) X = c * Ev k d t n f X := by
  induction n with
  | zero => intro t f X; rfl
  | succ n ih =>
    intro t f X
    simp only [Ev]
    have : Ev k d (t + 1) n (fun Y => c * f Y) = fun Y => c * Ev k d (t + 1) n f Y :=
      funext fun Y => ih _ _ _
    rw [this, T1_const_mul]

/-- A function that does not rise on average in one step does not rise over `n` steps. -/
lemma Ev_super {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (W : ℕ → ℕ → ℝ) (n : ℕ) :
    ∀ t X, 1 ≤ X → X ≤ t →
      (∀ t' Y, t ≤ t' → t' < t + n → X ≤ Y → Y ≤ t' → T1 k d t' (W (t' + 1)) Y ≤ W t' Y) →
      Ev k d t n (W (t + n)) X ≤ W t X := by
  induction n with
  | zero => intro t X _ _ _; simp [Ev]
  | succ n ih =>
    intro t X hX hXt h
    simp only [Ev]
    refine le_trans ?_ (h t X le_rfl (by omega) le_rfl hXt)
    have e : t + (n + 1) = t + 1 + n := by omega
    rw [e]
    apply T1_mono hd0 hd1 hX hXt
    · exact ih _ _ (by omega) (by omega) fun t' Y h1 h2 h3 h4 =>
        h t' Y (by omega) (by omega) (by omega) h4
    · exact ih _ _ hX (by omega) fun t' Y h1 h2 h3 h4 => h t' Y (by omega) (by omega) h3 h4

/-! ## Analytic facts -/

noncomputable def rr (x : ℝ) : ℝ := x * log (1 + 1 / x)

lemma rr_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : rr x ≤ rr y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have key : (1 + 1 / x) ^ (x / y) ≤ 1 + (x / y) * (1 / x) := by
    apply rpow_one_add_le_one_add_mul_self
    · have : 0 ≤ 1 / x := by positivity
      linarith
    · positivity
    · exact (div_le_one hy).2 hxy
  have h1 : (x / y) * (1 / x) = 1 / y := by field_simp
  rw [h1] at key
  have h0 : (0:ℝ) < 1 + 1 / x := by positivity
  have := log_le_log (rpow_pos_of_pos h0 _) key
  rw [log_rpow h0] at this
  unfold rr
  have := mul_le_mul_of_nonneg_left this hy.le
  calc x * log (1 + 1 / x) = y * (x / y * log (1 + 1 / x)) := by field_simp
    _ ≤ y * log (1 + 1 / y) := this

lemma rr_ge {x : ℝ} (hx : 0 < x) : x / (x + 1) ≤ rr x := by
  have h0 : (0:ℝ) < 1 + 1 / x := by positivity
  have := one_sub_inv_le_log_of_pos h0
  have e : 1 - (1 + 1 / x)⁻¹ = 1 / (x + 1) := by field_simp; ring
  rw [e] at this
  unfold rr
  calc x / (x + 1) = x * (1 / (x + 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this hx.le

lemma exp_neg_le {t : ℝ} (ht : 0 ≤ t) : exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have h := quadratic_le_exp_of_nonneg ht
  have h0 : 0 < 1 + t + t ^ 2 / 2 := by positivity
  rw [exp_neg]
  calc (exp t)⁻¹ ≤ (1 + t + t ^ 2 / 2)⁻¹ := inv_anti₀ h0 h
    _ ≤ 1 - t + t ^ 2 / 2 := by
      rw [inv_le_iff_one_le_mul₀ h0]
      nlinarith [sq_nonneg (t ^ 2)]

lemma h_ge (k : ℕ) {p δ : ℝ} (hp0 : 0 ≤ p) (hpδ : p ≤ δ) (hδ : δ ≤ 1) :
    (k:ℝ) * (1 - δ) ^ (k - 1) * p ≤ 1 - (1 - p) ^ k := by
  have h1 : (∑ i ∈ range k, (1 - p) ^ i) * ((1 - p) - 1) = (1 - p) ^ k - 1 := geom_sum_mul _ _
  have h2 : (k:ℝ) * (1 - δ) ^ (k - 1) ≤ ∑ i ∈ range k, (1 - p) ^ i := by
    have : ∀ i ∈ range k, (1 - δ) ^ (k - 1) ≤ (1 - p) ^ i := by
      intro i hi
      rw [mem_range] at hi
      calc (1 - δ) ^ (k - 1) ≤ (1 - p) ^ (k - 1) :=
            pow_le_pow_left₀ (by linarith) (by linarith) _
        _ ≤ (1 - p) ^ i := pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
    have := sum_le_sum this
    simpa using this
  have h3 := mul_le_mul_of_nonneg_right h2 hp0
  nlinarith [h1, h3]

/-- The one-step inequality for `p^(-a)`. -/
lemma T1_rpow {d a : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (ha : 0 < a)
    (haL : a * log (1 + 1 / (1 - d)) ≤ 2) {t X : ℕ} (hX : 1 ≤ X) (hXt : X ≤ t) (lam : ℝ)
    (hlam : 0 ≤ lam)
    (hc : lam + a ≤ a * (rr ((X:ℝ) - d) * (HH k d t X / pp d t X)
      * (1 - a * log (1 + 1 / (1 - d)) / 2))) :
    T1 k d t (fun Y => ((t + 1 : ℕ) + 1 - d : ℝ) ^ lam * pp d (t + 1) Y ^ (-a)) X
      ≤ ((t:ℝ) + 1 - d) ^ lam * pp d t X ^ (-a) := by
  obtain ⟨hp0, hp1⟩ := pp_mem hd0 hd1 hX hXt
  obtain ⟨hH0, hH1⟩ := HH_mem (k := k) hd0 hd1 hX hXt
  have hXr : (1:ℝ) ≤ X := by exact_mod_cast hX
  have htr : (X:ℝ) ≤ t := by exact_mod_cast hXt
  set x : ℝ := (X:ℝ) - d with hx
  set b : ℝ := (t:ℝ) + 1 - d with hb
  set p := pp d t X with hp
  set H := HH k d t X with hH
  set L := log (1 + 1 / (1 - d)) with hL
  have hx0 : 0 < x := by rw [hx]; linarith
  have hxd : 1 - d ≤ x := by rw [hx]; linarith
  have hb0 : 0 < b := by rw [hb]; linarith
  have hpx : p = x / b := rfl
  have hcast : (((t + 1 : ℕ) : ℝ) + 1 - d) = b + 1 := by rw [hb]; push_cast; ring
  have hp_same : pp d (t + 1) X = p * (b / (b + 1)) := by
    unfold pp
    rw [hcast, hpx, ← hx]
    field_simp
  have hp_next : pp d (t + 1) (X + 1) = p * (1 + 1 / x) * (b / (b + 1)) := by
    unfold pp
    rw [hcast, hpx]
    have : (((X + 1 : ℕ)) : ℝ) - d = x + 1 := by rw [hx]; push_cast; ring
    rw [this]
    field_simp
  have hx1 : (0:ℝ) < 1 + 1 / x := by positivity
  set ta := a * log (1 + 1 / x) with hta
  have hta0 : 0 ≤ ta := by
    apply mul_nonneg ha.le
    apply log_nonneg
    have : 0 ≤ 1 / x := by positivity
    linarith
  have htaL : ta ≤ a * L := by
    apply mul_le_mul_of_nonneg_left _ ha.le
    apply log_le_log hx1
    have : 1 / x ≤ 1 / (1 - d) := one_div_le_one_div_of_le (by linarith) hxd
    linarith
  have hpow : (1 + 1 / x) ^ (-a) = exp (-ta) := by
    rw [rpow_def_of_pos hx1, hta]; ring_nf
  have hq0 : 0 < b / (b + 1) := by positivity
  have e1 : pp d (t + 1) X ^ (-a) = p ^ (-a) * (b / (b + 1)) ^ (-a) := by
    rw [hp_same, mul_rpow hp0.le hq0.le]
  have e2 : pp d (t + 1) (X + 1) ^ (-a) = p ^ (-a) * exp (-ta) * (b / (b + 1)) ^ (-a) := by
    rw [hp_next, mul_rpow (by positivity) hq0.le, mul_rpow hp0.le hx1.le, hpow]
  have e3 : (b / (b + 1)) ^ (-a) = (1 + 1 / b) ^ a := by
    have : b / (b + 1) = (1 + 1 / b)⁻¹ := by field_simp
    rw [this, inv_rpow (by positivity), rpow_neg (by positivity), inv_inv]
  have hlhs : T1 k d t (fun Y => ((t + 1 : ℕ) + 1 - d : ℝ) ^ lam * pp d (t + 1) Y ^ (-a)) X
      = (b ^ lam * p ^ (-a)) * ((1 + 1 / b) ^ (lam + a) * (1 - H * (1 - exp (-ta)))) := by
    unfold T1
    beta_reduce
    rw [← hH, hcast, e1, e2, e3]
    have : (b + 1) ^ lam = b ^ lam * (1 + 1 / b) ^ lam := by
      rw [← mul_rpow hb0.le (by positivity)]
      congr 1
      field_simp
    rw [this, rpow_add (by positivity : (0:ℝ) < 1 + 1 / b)]
    ring
  rw [hlhs]
  have hfac : (1 + 1 / b) ^ (lam + a) * (1 - H * (1 - exp (-ta))) ≤ 1 := by
    have h1 : (1 + 1 / b) ^ (lam + a) ≤ exp ((lam + a) / b) := by
      rw [rpow_def_of_pos (by positivity)]
      apply exp_le_exp.2
      have h2 : log (1 + 1 / b) ≤ 1 / b := by
        have := log_le_sub_one_of_pos (show (0:ℝ) < 1 + 1 / b by positivity)
        linarith
      calc log (1 + 1 / b) * (lam + a) ≤ (1 / b) * (lam + a) :=
            mul_le_mul_of_nonneg_right h2 (by linarith)
        _ = (lam + a) / b := by ring
    have hg : ta * (1 - a * L / 2) ≤ 1 - exp (-ta) := by
      have := exp_neg_le hta0
      nlinarith [mul_le_mul_of_nonneg_left htaL hta0]
    have h3 : 1 - H * (1 - exp (-ta)) ≤ exp (-(H * (1 - exp (-ta)))) := by
      have := add_one_le_exp (-(H * (1 - exp (-ta))))
      linarith
    have h4 : (lam + a) / b ≤ H * (1 - exp (-ta)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hg hH0)
      have : H * (ta * (1 - a * L / 2)) = a * (rr x * (H / p) * (1 - a * L / 2)) / b := by
        rw [hta, hpx]
        unfold rr
        field_simp
      rw [this]
      gcongr
    have h5 : 0 ≤ 1 - H * (1 - exp (-ta)) := by
      have : exp (-ta) ≤ 1 := by
        rw [← exp_zero]; exact exp_le_exp.2 (by linarith)
      nlinarith [exp_pos (-ta)]
    calc _ ≤ exp ((lam + a) / b) * exp (-(H * (1 - exp (-ta)))) :=
          mul_le_mul h1 h3 h5 (exp_pos _).le
      _ = exp ((lam + a) / b - H * (1 - exp (-ta))) := by rw [← exp_add]; ring_nf
      _ ≤ exp 0 := exp_le_exp.2 (by linarith)
      _ = 1 := exp_zero
  calc _ ≤ (b ^ lam * p ^ (-a)) * 1 :=
        mul_le_mul_of_nonneg_left hfac
          (mul_nonneg (rpow_nonneg hb0.le _) (rpow_nonneg hp0.le _))
    _ = _ := mul_one _

/-! ## The three phases -/

/-- Phase one: the set of descendants has reached `K` nodes. -/
lemma phase_one {d a δ0 c0 K : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (ha : 0 < a)
    (haL : a * log (1 + 1 / (1 - d)) ≤ 2) (hδ : δ0 ≤ 1) (hc0 : 1 ≤ c0) (hK : 0 < K)
    (hc : c0 ≤ rr (1 - d) * ((k:ℝ) * (1 - δ0) ^ (k - 1)) * (1 - a * log (1 + 1 / (1 - d)) / 2))
    {m s : ℕ} (hm : 1 ≤ m) (hms : m ≤ s) (hKm : K / ((m:ℝ) + 1 - d) ≤ δ0) :
    Ev k d m (s - m) (fun X => if (X:ℝ) - d < K then 1 else 0) 1
      ≤ (K / (1 - d)) ^ a * (((m:ℝ) + 1 - d) / ((s:ℝ) + 1 - d)) ^ (a * c0) := by
  set L := log (1 + 1 / (1 - d)) with hL
  set lam := a * (c0 - 1) with hlam
  have hlam0 : 0 ≤ lam := mul_nonneg ha.le (by linarith)
  have hbm : 0 < (m:ℝ) + 1 - d := den_pos hd1.le hm
  have hbs : 0 < (s:ℝ) + 1 - d := den_pos hd1.le (le_trans hm hms)
  set W : ℕ → ℕ → ℝ := fun t X =>
    if (X:ℝ) - d < K then ((t:ℝ) + 1 - d) ^ lam * pp d t X ^ (-a) else 0 with hW
  have hbt : ∀ t : ℕ, m ≤ t → 0 < (t:ℝ) + 1 - d := fun t ht => den_pos hd1.le (le_trans hm ht)
  have hWnn : ∀ t X, m ≤ t → 1 ≤ X → X ≤ t → 0 ≤ ((t:ℝ) + 1 - d) ^ lam * pp d t X ^ (-a) :=
    fun t X ht h1 h2 => mul_nonneg (rpow_nonneg (hbt t ht).le _)
      (rpow_nonneg (pp_mem hd0 hd1 h1 h2).1.le _)
  have hsuper : Ev k d m (s - m) (W (m + (s - m))) 1 ≤ W m 1 := by
    refine Ev_super hd0 hd1 W (s - m) m 1 le_rfl hm (fun t Y ht _ hY hYt => ?_)
    by_cases hYK : (Y:ℝ) - d < K
    · have hle : T1 k d t (W (t + 1)) Y
          ≤ T1 k d t (fun Z => ((t + 1 : ℕ) + 1 - d : ℝ) ^ lam * pp d (t + 1) Z ^ (-a)) Y := by
        have : ∀ Z, 1 ≤ Z → Z ≤ t + 1 → W (t + 1) Z
            ≤ ((t + 1 : ℕ) + 1 - d : ℝ) ^ lam * pp d (t + 1) Z ^ (-a) := by
          intro Z h1 h2
          simp only [hW]
          split
          · exact le_rfl
          · exact hWnn (t + 1) Z (by omega) h1 h2
        exact T1_mono hd0 hd1 hY hYt (this _ (by omega) (by omega)) (this _ hY (by omega))
      have hWt : W t Y = ((t:ℝ) + 1 - d) ^ lam * pp d t Y ^ (-a) := by
        simp only [hW]; rw [if_pos hYK]
      rw [hWt]
      refine le_trans hle (T1_rpow hd0 hd1 ha haL hY hYt lam hlam0 ?_)
      have e : lam + a = a * c0 := by rw [hlam]; ring
      rw [e]
      apply mul_le_mul_of_nonneg_left _ ha.le
      obtain ⟨hp0, hp1⟩ := pp_mem hd0 hd1 hY hYt
      have hpδ : pp d t Y ≤ δ0 := by
        refine le_trans ?_ hKm
        unfold pp
        have h1 : (0:ℝ) ≤ (Y:ℝ) - d := by
          have : (1:ℝ) ≤ Y := by exact_mod_cast hY
          linarith
        have h2 : (m:ℝ) ≤ t := by exact_mod_cast ht
        exact div_le_div₀ hK.le hYK.le hbm (by linarith)
      have hH : (k:ℝ) * (1 - δ0) ^ (k - 1) ≤ HH k d t Y / pp d t Y := by
        rw [le_div_iff₀ hp0]
        exact h_ge k hp0.le hpδ hδ
      have hY1 : (1:ℝ) ≤ Y := by exact_mod_cast hY
      have hr : rr (1 - d) ≤ rr ((Y:ℝ) - d) := rr_mono (by linarith) (by linarith)
      have hr0 : 0 ≤ rr (1 - d) := by
        refine le_trans ?_ (rr_ge (by linarith : (0:ℝ) < 1 - d))
        exact div_nonneg (by linarith) (by linarith)
      have hfac : 0 ≤ 1 - a * L / 2 := by linarith
      refine le_trans hc (mul_le_mul_of_nonneg_right ?_ hfac)
      exact mul_le_mul hr hH (mul_nonneg (by positivity) (pow_nonneg (by linarith) _))
        (le_trans hr0 hr)
    · have hWt : W t Y = 0 := by simp only [hW]; rw [if_neg hYK]
      have hW1 : ∀ Z, Y ≤ Z → W (t + 1) Z = 0 := by
        intro Z hZ
        have : ¬ ((Z:ℝ) - d < K) := by
          have : (Y:ℝ) ≤ Z := by exact_mod_cast hZ
          intro hc; exact hYK (by linarith)
        simp only [hW]; rw [if_neg this]
      rw [hWt]
      unfold T1
      rw [hW1 _ (by omega), hW1 _ le_rfl]
      simp
  have hms' : m + (s - m) = s := by omega
  rw [hms'] at hsuper
  set C : ℝ := ((s:ℝ) + 1 - d) ^ lam * (((s:ℝ) + 1 - d) / K) ^ a with hC
  have hC0 : 0 < C := mul_pos (rpow_pos_of_pos hbs _) (rpow_pos_of_pos (div_pos hbs hK) _)
  have hdom : Ev k d m (s - m) (fun X => if (X:ℝ) - d < K then 1 else 0) 1
      ≤ Ev k d m (s - m) (fun X => C⁻¹ * W s X) 1 := by
    refine Ev_mono hd0 hd1 (s - m) m 1 _ _ le_rfl hm (fun Y hY hYs => ?_)
    rw [hms'] at hYs
    by_cases hYK : (Y:ℝ) - d < K
    · rw [if_pos hYK, inv_mul_eq_div, le_div_iff₀ hC0, one_mul]
      have hWs : W s Y = ((s:ℝ) + 1 - d) ^ lam * pp d s Y ^ (-a) := by
        simp only [hW]; rw [if_pos hYK]
      rw [hWs, hC]
      apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hbs.le _)
      obtain ⟨hp0, _⟩ := pp_mem hd0 hd1 hY hYs
      rw [rpow_neg hp0.le, ← inv_rpow hp0.le]
      apply rpow_le_rpow (div_nonneg hbs.le hK.le) _ ha.le
      unfold pp
      rw [inv_div]
      have : (0:ℝ) < (Y:ℝ) - d := by
        have : (1:ℝ) ≤ Y := by exact_mod_cast hY
        linarith
      exact div_le_div_of_nonneg_left hbs.le this hYK.le
    · rw [if_neg hYK]
      have : W s Y = 0 := by simp only [hW]; rw [if_neg hYK]
      rw [this, mul_zero]
  rw [Ev_const_mul] at hdom
  refine le_trans hdom (le_trans (mul_le_mul_of_nonneg_left hsuper (inv_nonneg.2 hC0.le)) ?_)
  have hp1 : pp d m 1 = (1 - d) / ((m:ℝ) + 1 - d) := by unfold pp; simp
  have hrhs0 : 0 ≤ (K / (1 - d)) ^ a * (((m:ℝ) + 1 - d) / ((s:ℝ) + 1 - d)) ^ (a * c0) :=
    mul_nonneg (rpow_nonneg (div_nonneg hK.le (by linarith)) _)
      (rpow_nonneg (div_nonneg hbm.le hbs.le) _)
  by_cases h1K : ((1:ℕ):ℝ) - d < K
  swap
  · have : W m 1 = 0 := by simp only [hW]; rw [if_neg h1K]
    rw [this, mul_zero]; exact hrhs0
  have hWm : W m 1 = ((m:ℝ) + 1 - d) ^ lam * ((1 - d) / ((m:ℝ) + 1 - d)) ^ (-a) := by
    simp only [hW]; rw [if_pos h1K, hp1]
  rw [hWm, inv_mul_eq_div, div_le_iff₀ hC0, hC]
  have h1d : 0 < 1 - d := by linarith
  apply le_of_eq
  have e : a * c0 = lam + a := by rw [hlam]; ring
  rw [e]
  rw [rpow_neg (div_nonneg h1d.le hbm.le), ← inv_rpow (div_nonneg h1d.le hbm.le), inv_div,
    div_rpow hbm.le h1d.le, div_rpow hK.le h1d.le, div_rpow hbm.le hbs.le,
    div_rpow hbs.le hK.le, rpow_add hbm, rpow_add hbs]
  have := (rpow_pos_of_pos hbs lam).ne'
  have := (rpow_pos_of_pos hbs a).ne'
  have := (rpow_pos_of_pos hK a).ne'
  have := (rpow_pos_of_pos h1d a).ne'
  field_simp

/-- Probability of not having had share `≥ δ` at any time in `[t, t+n]`. -/
noncomputable def GG (k : ℕ) (d δ : ℝ) : ℕ → ℕ → ℕ → ℝ
  | t, 0, X => if pp d t X < δ then 1 else 0
  | t, n + 1, X => if pp d t X < δ then T1 k d t (GG k d δ (t + 1) n) X else 0

/-- Phase two: the share reaches `δ`. -/
lemma phase_two {d a δ κ K : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (ha : 0 < a)
    (haL : a * log (1 + 1 / (1 - d)) ≤ 2) (hδ0 : 0 < δ) (hδ : δ ≤ 1) (hκ : 1 ≤ κ) (hK : 0 < K)
    (hc : κ ≤ K / (K + 1) * ((k:ℝ) * (1 - δ) ^ (k - 1)) * (1 - a * log (1 + 1 / (1 - d)) / 2))
    (n : ℕ) : ∀ t X : ℕ, 1 ≤ X → X ≤ t → K ≤ (X:ℝ) - d →
      GG k d δ t n X ≤ (((t:ℝ) + 1 - d) ^ (a * (κ - 1)) * pp d t X ^ (-a))
        * (δ ^ a / (((t + n : ℕ) : ℝ) + 1 - d) ^ (a * (κ - 1))) := by
  set L := log (1 + 1 / (1 - d)) with hL
  set lam := a * (κ - 1) with hlam
  have hlam0 : 0 ≤ lam := mul_nonneg ha.le (by linarith)
  have hbt : ∀ t : ℕ, 1 ≤ t → 0 < (t:ℝ) + 1 - d := fun t ht => den_pos hd1.le ht
  have hRnn : ∀ t n' X : ℕ, 1 ≤ X → X ≤ t →
      0 ≤ (((t:ℝ) + 1 - d) ^ lam * pp d t X ^ (-a))
        * (δ ^ a / (((t + n' : ℕ) : ℝ) + 1 - d) ^ lam) := by
    intro t n' X h1 h2
    exact mul_nonneg (mul_nonneg (rpow_nonneg (hbt t (by omega)).le _)
      (rpow_nonneg (pp_mem hd0 hd1 h1 h2).1.le _))
      (div_nonneg (rpow_nonneg hδ0.le _) (rpow_nonneg (hbt _ (by omega)).le _))
  induction n with
  | zero =>
    intro t X hX hXt _
    obtain ⟨hp0, _⟩ := pp_mem hd0 hd1 hX hXt
    simp only [GG, Nat.add_zero]
    split
    · rename_i h
      have hb := rpow_pos_of_pos (hbt t (by omega)) lam
      have e : (((t:ℝ) + 1 - d) ^ lam * pp d t X ^ (-a)) * (δ ^ a / ((t:ℝ) + 1 - d) ^ lam)
          = (δ / pp d t X) ^ a := by
        rw [rpow_neg hp0.le, div_rpow hδ0.le hp0.le]
        have := hb.ne'
        field_simp
      rw [e]
      exact one_le_rpow ((one_le_div hp0).2 h.le) ha.le
    · have := hRnn t 0 X hX hXt
      simpa using this
  | succ n ih =>
    intro t X hX hXt hXK
    obtain ⟨hp0, _⟩ := pp_mem hd0 hd1 hX hXt
    simp only [GG]
    split
    swap
    · exact hRnn t (n + 1) X hX hXt
    rename_i hpδ
    set C : ℝ := δ ^ a / (((t + (n + 1) : ℕ) : ℝ) + 1 - d) ^ lam with hC
    have hC0 : 0 ≤ C := div_nonneg (rpow_nonneg hδ0.le _) (rpow_nonneg (hbt _ (by omega)).le _)
    have hstep : T1 k d t (GG k d δ (t + 1) n) X
        ≤ T1 k d t (fun Z => C * (((t + 1 : ℕ) + 1 - d : ℝ) ^ lam * pp d (t + 1) Z ^ (-a))) X := by
      have e : t + 1 + n = t + (n + 1) := by omega
      have : ∀ Z : ℕ, 1 ≤ Z → Z ≤ t + 1 → X ≤ Z → GG k d δ (t + 1) n Z
          ≤ C * (((t + 1 : ℕ) + 1 - d : ℝ) ^ lam * pp d (t + 1) Z ^ (-a)) := by
        intro Z h1 h2 h3
        have hZ : K ≤ (Z:ℝ) - d := by
          have : (X:ℝ) ≤ Z := by exact_mod_cast h3
          linarith
        have := ih (t + 1) Z h1 h2 hZ
        rw [e, ← hC] at this
        rwa [mul_comm C]
      exact T1_mono hd0 hd1 hX hXt (this _ (by omega) (by omega) (by omega))
        (this _ hX (by omega) le_rfl)
    rw [T1_const_mul] at hstep
    refine le_trans hstep ?_
    rw [mul_comm (((t:ℝ) + 1 - d) ^ lam * pp d t X ^ (-a))]
    apply mul_le_mul_of_nonneg_left _ hC0
    refine T1_rpow hd0 hd1 ha haL hX hXt lam hlam0 ?_
    have e : lam + a = a * κ := by rw [hlam]; ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ ha.le
    have hH : (k:ℝ) * (1 - δ) ^ (k - 1) ≤ HH k d t X / pp d t X := by
      rw [le_div_iff₀ hp0]
      exact h_ge k hp0.le hpδ.le hδ
    have hr : K / (K + 1) ≤ rr ((X:ℝ) - d) := by
      refine le_trans ?_ (rr_mono hK hXK)
      exact rr_ge hK
    have hfac : 0 ≤ 1 - a * L / 2 := by linarith
    refine le_trans hc (mul_le_mul_of_nonneg_right ?_ hfac)
    exact mul_le_mul hr hH (mul_nonneg (by positivity) (pow_nonneg (by linarith) _))
      (le_trans (div_nonneg hK.le (by linarith)) hr)

noncomputable def phi (δ p : ℝ) : ℝ := (max 0 (δ - p)) ^ 2

lemma phi_le (δ p y : ℝ) :
    phi δ y ≤ phi δ p - 2 * max 0 (δ - p) * (y - p) + (y - p) ^ 2 := by
  unfold phi
  rcases le_total (δ - p) 0 with h1 | h1 <;> rcases le_total (δ - y) 0 with h2 | h2
  · rw [max_eq_left h1, max_eq_left h2]; nlinarith [sq_nonneg (y - p)]
  · rw [max_eq_left h1, max_eq_right h2]; nlinarith [mul_nonneg h2 (by linarith : (0:ℝ) ≤ p - δ)]
  · rw [max_eq_right h1, max_eq_left h2]; nlinarith [sq_nonneg (δ - y)]
  · rw [max_eq_right h1, max_eq_right h2]; nlinarith

noncomputable def sq_tail (d : ℝ) (t n : ℕ) : ℝ := ∑ j ∈ range n, 1 / (((t + j : ℕ) : ℝ) + 2 - d) ^ 2

noncomputable def decay (d δ : ℝ) (t n : ℕ) : ℝ :=
  ∏ j ∈ range n, (1 - δ / (2 * (((t + j : ℕ) : ℝ) + 2 - d)))

/-- Phase three: once the share is `δ`, almost every node reaches `m`. -/
lemma phase_three {d δ : ℝ} (hk : 2 ≤ k) (hd0 : 0 ≤ d) (hd1 : d < 1) (hδ0 : 0 < δ) (hδ : δ ≤ 1)
    (n : ℕ) : ∀ t X : ℕ, 1 ≤ X → X ≤ t →
      Ev k d t n (fun Y => 1 - pp d (t + n) Y) X
        ≤ decay d δ t n * (1 - pp d t X) + 4 / δ ^ 2 * (phi δ (pp d t X) + sq_tail d t n) := by
  induction n with
  | zero =>
    intro t X _ _
    have h1 : 0 ≤ 4 / δ ^ 2 * (phi δ (pp d t X) + sq_tail d t 0) := by
      apply mul_nonneg (by positivity)
      exact add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => by positivity)
    simp only [Ev, decay, range_zero, prod_empty, one_mul, Nat.add_zero]
    linarith
  | succ n ih =>
    intro t X hX hXt
    obtain ⟨hp0, hp1⟩ := pp_mem hd0 hd1 hX hXt
    have hfac : ∀ j : ℕ, 1 ≤ j → 0 ≤ 1 - δ / (2 * ((j:ℝ) + 2 - d)) := by
      intro j hj
      have : (1:ℝ) ≤ j := by exact_mod_cast hj
      rw [sub_nonneg, div_le_one (by linarith)]
      linarith
    have hdecay0 : ∀ t' n', 1 ≤ t' → 0 ≤ decay d δ t' n' := fun t' n' ht =>
      prod_nonneg fun j _ => hfac _ (by omega)
    have htail0 : ∀ t' n', 0 ≤ sq_tail d t' n' := fun _ _ => sum_nonneg fun _ _ => by positivity
    by_cases hsmall : pp d t X < δ / 2
    · have h1 : Ev k d t (n + 1) (fun Y => 1 - pp d (t + (n + 1)) Y) X ≤ 1 := by
        refine le_trans (Ev_mono hd0 hd1 (n + 1) t X _ (fun _ => 1) hX hXt
          (fun Y hY hYt => ?_)) (le_of_eq (Ev_const d 1 (n + 1) t X))
        have := (pp_mem hd0 hd1 (le_trans hX hY) hYt).1
        linarith
      have h2 : 1 ≤ 4 / δ ^ 2 * phi δ (pp d t X) := by
        have h3 : δ / 2 ≤ max 0 (δ - pp d t X) := le_trans (by linarith) (le_max_right _ _)
        have h4 : (δ / 2) ^ 2 ≤ phi δ (pp d t X) := pow_le_pow_left₀ (by positivity) h3 2
        have h5 : 4 / δ ^ 2 * (δ / 2) ^ 2 = 1 := by have := hδ0.ne'; field_simp; ring
        rw [← h5]
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
      have h6 := mul_nonneg (hdecay0 t (n + 1) (by omega)) (by linarith : 0 ≤ 1 - pp d t X)
      have h7 := mul_nonneg (show (0:ℝ) ≤ 4 / δ ^ 2 by positivity) (htail0 t (n + 1))
      rw [mul_add]
      linarith
    · push Not at hsmall
      have e : t + (n + 1) = t + 1 + n := by omega
      set D := decay d δ (t + 1) n with hD
      set S := sq_tail d (t + 1) n with hS
      have hD0 : 0 ≤ D := hdecay0 _ _ (by omega)
      set b : ℝ := (t:ℝ) + 1 - d with hb
      have hXr : (1:ℝ) ≤ X := by exact_mod_cast hX
      have htr : (X:ℝ) ≤ t := by exact_mod_cast hXt
      have hb0 : 0 < b := by rw [hb]; linarith
      have hcast : (((t + 1 : ℕ) : ℝ) + 1 - d) = b + 1 := by rw [hb]; push_cast; ring
      set p := pp d t X with hp
      set H := HH k d t X with hH
      obtain ⟨hH0, hH1⟩ := HH_mem (k := k) hd0 hd1 hX hXt
      have hp_same : pp d (t + 1) X = p - p / (b + 1) := by
        rw [hp]; unfold pp; rw [hcast, ← hb]; field_simp; ring
      have hp_next : pp d (t + 1) (X + 1) = p + (1 - p) / (b + 1) := by
        rw [hp]; unfold pp; rw [hcast, ← hb]; push_cast; field_simp
        rw [hb]; ring
      have hstep : Ev k d t (n + 1) (fun Y => 1 - pp d (t + (n + 1)) Y) X
          ≤ T1 k d t (fun Z => D * (1 - pp d (t + 1) Z)
              + 4 / δ ^ 2 * (phi δ (pp d (t + 1) Z) + S)) X := by
        simp only [Ev]
        rw [e]
        exact T1_mono hd0 hd1 hX hXt (ih (t + 1) (X + 1) (by omega) (by omega))
          (ih (t + 1) X hX (by omega))
      have hsplit : T1 k d t (fun Z => D * (1 - pp d (t + 1) Z)
              + 4 / δ ^ 2 * (phi δ (pp d (t + 1) Z) + S)) X
          = D * T1 k d t (fun Z => 1 - pp d (t + 1) Z) X
            + 4 / δ ^ 2 * (T1 k d t (fun Z => phi δ (pp d (t + 1) Z)) X + S) := by
        unfold T1; ring
      have hHp : p ≤ H := by
        have h1 : (1 - p) ^ k ≤ (1 - p) ^ 1 :=
          pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
        rw [hH]; unfold HH; rw [← hp]
        rw [pow_one] at h1; linarith
      have hHpq : p * (1 - p) ≤ H - p := by
        have h1 : (1 - p) ^ k ≤ (1 - p) ^ 2 :=
          pow_le_pow_of_le_one (by linarith) (by linarith) hk
        rw [hH]; unfold HH; rw [← hp]
        nlinarith
      have hq : T1 k d t (fun Z => 1 - pp d (t + 1) Z) X ≤ (1 - p) * (1 - δ / (2 * (b + 1))) := by
        have h1 : T1 k d t (fun Z => 1 - pp d (t + 1) Z) X = (1 - p) - (H - p) / (b + 1) := by
          unfold T1; beta_reduce; rw [← hH, hp_next, hp_same]
          have : b + 1 ≠ 0 := by positivity
          field_simp; ring
        rw [h1]
        have h2 : δ / 2 * (1 - p) ≤ H - p :=
          le_trans (mul_le_mul_of_nonneg_right hsmall (by linarith)) hHpq
        have h3 : (1 - p) * (1 - δ / (2 * (b + 1)))
            = (1 - p) - (δ / 2 * (1 - p)) / (b + 1) := by
          have : b + 1 ≠ 0 := by positivity
          field_simp
        rw [h3]
        have h4 := div_le_div_of_nonneg_right h2 (show (0:ℝ) ≤ b + 1 by positivity)
        linarith
      have hphi : T1 k d t (fun Z => phi δ (pp d (t + 1) Z)) X ≤ phi δ p + 1 / (b + 1) ^ 2 := by
        have hb1 : b + 1 ≠ 0 := by positivity
        have h1 := phi_le δ p (pp d (t + 1) (X + 1))
        have h2 := phi_le δ p (pp d (t + 1) X)
        unfold T1
        rw [← hH]
        refine le_trans (add_le_add (mul_le_mul_of_nonneg_left h1 hH0)
          (mul_le_mul_of_nonneg_left h2 (by linarith))) ?_
        rw [hp_next, hp_same]
        have h3 : H * (phi δ p - 2 * max 0 (δ - p) * (p + (1 - p) / (b + 1) - p)
                + (p + (1 - p) / (b + 1) - p) ^ 2)
              + (1 - H) * (phi δ p - 2 * max 0 (δ - p) * (p - p / (b + 1) - p)
                + (p - p / (b + 1) - p) ^ 2)
            = phi δ p - 2 * max 0 (δ - p) * ((H - p) / (b + 1))
              + (H * (1 - p) ^ 2 + (1 - H) * p ^ 2) / (b + 1) ^ 2 := by
          field_simp
          ring
        rw [h3]
        have h4 : 0 ≤ 2 * max 0 (δ - p) * ((H - p) / (b + 1)) :=
          mul_nonneg (mul_nonneg (by norm_num) (le_max_left _ _))
            (div_nonneg (by linarith) (by positivity))
        have h5 : H * (1 - p) ^ 2 + (1 - H) * p ^ 2 ≤ 1 := by
          have e1 : (1 - p) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
          have e2 : p ^ 2 ≤ 1 := pow_le_one₀ hp0.le hp1.le
          calc _ ≤ H * 1 + (1 - H) * 1 :=
                add_le_add (mul_le_mul_of_nonneg_left e1 hH0)
                  (mul_le_mul_of_nonneg_left e2 (by linarith))
            _ = 1 := by ring
        have h6 := div_le_div_of_nonneg_right h5 (sq_nonneg (b + 1))
        linarith
      have hb2 : b + 1 = (t:ℝ) + 2 - d := by rw [hb]; ring
      have hdec : decay d δ t (n + 1) = D * (1 - δ / (2 * (b + 1))) := by
        rw [hD]; unfold decay
        rw [prod_range_succ', hb2]
        congr 1
        refine prod_congr rfl fun j _ => ?_
        rw [show t + (j + 1) = t + 1 + j by omega]
      have htl : sq_tail d t (n + 1) = S + 1 / (b + 1) ^ 2 := by
        rw [hS]; unfold sq_tail
        rw [sum_range_succ', hb2]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        rw [show t + (j + 1) = t + 1 + j by omega]
      refine le_trans hstep ?_
      rw [hsplit, hdec, htl]
      have h1 := mul_le_mul_of_nonneg_left hq hD0
      have h2 := mul_le_mul_of_nonneg_left
        (add_le_add_right hphi S) (show (0:ℝ) ≤ 4 / δ ^ 2 by positivity)
      have h3 : D * ((1 - p) * (1 - δ / (2 * (b + 1))))
          = D * (1 - δ / (2 * (b + 1))) * (1 - p) := by ring
      have h4 : 4 / δ ^ 2 * (S + (phi δ p + 1 / (b + 1) ^ 2))
          = 4 / δ ^ 2 * (phi δ p + (S + 1 / (b + 1) ^ 2)) := by ring
      linarith

/-- Strong Markov step: split at the first time the share reaches `δ`. -/
lemma split_at {d δ B : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (F : ℕ → ℝ) (hF : ∀ Y, F Y ≤ 1)
    (hB : 0 ≤ B) (e : ℕ) (n : ℕ) : ∀ t X : ℕ, 1 ≤ X → X ≤ t → t + n ≤ e →
      (∀ t' Y : ℕ, t ≤ t' → t' ≤ t + n → 1 ≤ Y → Y ≤ t' → δ ≤ pp d t' Y →
        Ev k d t' (e - t') F Y ≤ B) →
      Ev k d t (e - t) F X ≤ B + GG k d δ t n X := by
  have hle1 : ∀ t X : ℕ, 1 ≤ X → X ≤ t → Ev k d t (e - t) F X ≤ 1 := by
    intro t X hX hXt
    refine le_trans (Ev_mono hd0 hd1 (e - t) t X F (fun _ => 1) hX hXt (fun Y _ _ => hF Y))
      (le_of_eq (Ev_const d 1 (e - t) t X))
  induction n with
  | zero =>
    intro t X hX hXt hte h
    simp only [GG]
    split
    · exact le_trans (hle1 t X hX hXt) (by linarith)
    · rename_i hp
      rw [add_zero]
      exact h t X le_rfl (by omega) hX hXt (not_lt.1 hp)
  | succ n ih =>
    intro t X hX hXt hte h
    simp only [GG]
    split
    swap
    · rename_i hp
      rw [add_zero]
      exact h t X le_rfl (by omega) hX hXt (not_lt.1 hp)
    have he : e - t = (e - (t + 1)) + 1 := by omega
    rw [he]
    simp only [Ev]
    have hstep : T1 k d t (Ev k d (t + 1) (e - (t + 1)) F) X
        ≤ T1 k d t (fun Z => B + GG k d δ (t + 1) n Z) X := by
      have : ∀ Z : ℕ, 1 ≤ Z → Z ≤ t + 1 → Ev k d (t + 1) (e - (t + 1)) F Z
          ≤ B + GG k d δ (t + 1) n Z := by
        intro Z h1 h2
        exact ih (t + 1) Z h1 h2 (by omega) fun t' Y a1 a2 a3 a4 a5 =>
          h t' Y (by omega) (by omega) a3 a4 a5
      exact T1_mono hd0 hd1 hX hXt (this _ (by omega) (by omega)) (this _ hX (by omega))
    rwa [T1_add, T1_const] at hstep

lemma sq_tail_le {d : ℝ} (hd1 : d ≤ 1) {t : ℕ} (ht : 1 ≤ t) (n : ℕ) : sq_tail d t n ≤ 1 / t := by
  have key : ∀ n : ℕ, sq_tail d t n ≤ 1 / (t:ℝ) - 1 / ((t + n : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero => simp [sq_tail]
    | succ n ih =>
      have e : sq_tail d t (n + 1) = sq_tail d t n + 1 / (((t + n : ℕ) : ℝ) + 2 - d) ^ 2 := by
        unfold sq_tail; rw [sum_range_succ]
      rw [e, show t + (n + 1) = (t + n) + 1 by omega, Nat.cast_add_one (t + n)]
      set u : ℝ := ((t + n : ℕ) : ℝ) with hu
      have hu0 : 0 < u := by rw [hu]; exact_mod_cast (by omega : 0 < t + n)
      have h1 : 1 / (u + 2 - d) ^ 2 ≤ 1 / (u * (u + 1)) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      have h2 : 1 / (u * (u + 1)) = 1 / u - 1 / (u + 1) := by
        have := hu0.ne'
        have : u + 1 ≠ 0 := by positivity
        field_simp
        ring
      linarith
  have h := key n
  have : (0:ℝ) ≤ 1 / ((t + n : ℕ) : ℝ) := by positivity
  linarith

lemma decay_le {d δ : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) {t : ℕ}
    (ht : 1 ≤ t) (n : ℕ) :
    decay d δ t n ≤ (((t:ℝ) + 2) / (((t + n : ℕ) : ℝ) + 2)) ^ (δ / 2) := by
  have htr : (1:ℝ) ≤ t := by exact_mod_cast ht
  induction n with
  | zero =>
    have : (((t:ℝ) + 2) / (((t + 0 : ℕ) : ℝ) + 2)) = 1 := by
      rw [Nat.add_zero]; exact div_self (by positivity)
    rw [this, one_rpow]
    simp [decay]
  | succ n ih =>
    have e : decay d δ t (n + 1) = decay d δ t n * (1 - δ / (2 * (((t + n : ℕ) : ℝ) + 2 - d))) := by
      unfold decay; rw [prod_range_succ]
    rw [e, show t + (n + 1) = (t + n) + 1 by omega, Nat.cast_add_one (t + n)]
    set u : ℝ := ((t + n : ℕ) : ℝ) with hu
    have hu1 : (1:ℝ) ≤ u := by rw [hu]; exact_mod_cast (by omega : 1 ≤ t + n)
    have hstep : 1 - δ / (2 * (u + 2 - d)) ≤ ((u + 2) / (u + 1 + 2)) ^ (δ / 2) := by
      have h1 : log ((u + 1 + 2) / (u + 2)) ≤ 1 / (u + 2) := by
        have h2 := log_le_sub_one_of_pos (show (0:ℝ) < (u + 1 + 2) / (u + 2) by positivity)
        have h3 : (u + 1 + 2) / (u + 2) - 1 = 1 / (u + 2) := by
          have : u + 2 ≠ 0 := by positivity
          field_simp
          ring
        linarith
      have h4 : -(δ / 2) * (1 / (u + 2)) ≤ log ((u + 2) / (u + 1 + 2)) * (δ / 2) := by
        have h5 : log ((u + 2) / (u + 1 + 2)) = -log ((u + 1 + 2) / (u + 2)) := by
          rw [← log_inv, inv_div]
        rw [h5]
        nlinarith [mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ δ / 2 by positivity)]
      rw [rpow_def_of_pos (show (0:ℝ) < (u + 2) / (u + 1 + 2) by positivity)]
      refine le_trans ?_ (exp_le_exp.2 h4)
      refine le_trans ?_ (add_one_le_exp _)
      have h6 : δ / 2 * (1 / (u + 2)) ≤ δ / (2 * (u + 2 - d)) := by
        have h7 : δ / 2 * (1 / (u + 2)) = δ / (2 * (u + 2)) := by
          have : u + 2 ≠ 0 := by positivity
          field_simp
        rw [h7]
        apply div_le_div_of_nonneg_left hδ0 (by nlinarith) (by linarith)
      nlinarith
    have h0 : 0 ≤ 1 - δ / (2 * (u + 2 - d)) := by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    refine le_trans (mul_le_mul ih hstep h0 (rpow_nonneg (by positivity) _)) ?_
    rw [← mul_rpow (by positivity) (by positivity)]
    apply le_of_eq
    congr 1
    have : u + 2 ≠ 0 := by positivity
    field_simp

/-- The whole chain: probability that node `e+1` does not reach `m`. -/
lemma key_bound {d a δ δ0 c0 κ K : ℝ} (hk : 2 ≤ k) (hd0 : 0 ≤ d) (hd1 : d < 1) (ha : 0 < a)
    (haL : a * log (1 + 1 / (1 - d)) ≤ 2) (hδpos : 0 < δ) (hδ : δ ≤ 1) (hδ0 : δ0 ≤ 1)
    (hc0 : 1 ≤ c0) (hκ : 1 ≤ κ) (hK : 0 < K)
    (hcA : c0 ≤ rr (1 - d) * ((k:ℝ) * (1 - δ0) ^ (k - 1)) * (1 - a * log (1 + 1 / (1 - d)) / 2))
    (hcB : κ ≤ K / (K + 1) * ((k:ℝ) * (1 - δ) ^ (k - 1)) * (1 - a * log (1 + 1 / (1 - d)) / 2))
    {m s u e : ℕ} (hm : 1 ≤ m) (hms : m ≤ s) (hsu : s ≤ u) (hue : u ≤ e)
    (hKm : K / ((m:ℝ) + 1 - d) ≤ δ0) :
    Ev k d m (e - m) (fun X => (1 - pp d e X) ^ k) 1
      ≤ (K / (1 - d)) ^ a * (((m:ℝ) + 1 - d) / ((s:ℝ) + 1 - d)) ^ (a * c0)
        + (δ / K) ^ a * (((s:ℝ) + 1 - d) ^ (a * κ) / ((u:ℝ) + 1 - d) ^ (a * (κ - 1)))
        + ((((u:ℝ) + 2) / ((e:ℝ) + 2)) ^ (δ / 2) + 4 / δ ^ 2 * (1 / (s:ℝ))) := by
  have hs1 : 1 ≤ s := le_trans hm hms
  have hbs : 0 < (s:ℝ) + 1 - d := den_pos hd1.le hs1
  have hbu : 0 < (u:ℝ) + 1 - d := den_pos hd1.le (le_trans hs1 hsu)
  set F : ℕ → ℝ := fun X => if 1 ≤ X ∧ X ≤ e then 1 - pp d e X else 0 with hFdef
  have hF1 : ∀ Y, F Y ≤ 1 := by
    intro Y
    simp only [hFdef]
    split
    · rename_i h
      have := (pp_mem hd0 hd1 h.1 h.2).1
      linarith
    · exact zero_le_one
  have hstart : Ev k d m (e - m) (fun X => (1 - pp d e X) ^ k) 1 ≤ Ev k d m (e - m) F 1 := by
    refine Ev_mono hd0 hd1 (e - m) m 1 _ _ le_rfl hm (fun Y hY hYe => ?_)
    have hYe' : Y ≤ e := by omega
    obtain ⟨h1, h2⟩ := pp_mem hd0 hd1 hY hYe'
    simp only [hFdef]
    rw [if_pos ⟨hY, hYe'⟩]
    calc (1 - pp d e Y) ^ k ≤ (1 - pp d e Y) ^ 1 :=
          pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
      _ = _ := pow_one _
  set E1 : ℝ := (δ / K) ^ a * (((s:ℝ) + 1 - d) ^ (a * κ) / ((u:ℝ) + 1 - d) ^ (a * (κ - 1)))
    with hE1
  set E2 : ℝ := (((u:ℝ) + 2) / ((e:ℝ) + 2)) ^ (δ / 2) + 4 / δ ^ 2 * (1 / (s:ℝ)) with hE2
  have hE10 : 0 ≤ E1 := mul_nonneg (rpow_nonneg (div_nonneg hδpos.le hK.le) _)
    (div_nonneg (rpow_nonneg hbs.le _) (rpow_nonneg hbu.le _))
  have hE20 : 0 ≤ E2 := add_nonneg (rpow_nonneg (by positivity) _) (by positivity)
  have hthree : ∀ t' Y : ℕ, s ≤ t' → t' ≤ u → 1 ≤ Y → Y ≤ t' → δ ≤ pp d t' Y →
      Ev k d t' (e - t') F Y ≤ E2 := by
    intro t' Y h1 h2 h3 h4 h5
    have ht'1 : 1 ≤ t' := le_trans hs1 h1
    have hte : t' + (e - t') = e := by omega
    have hFle : Ev k d t' (e - t') F Y
        ≤ Ev k d t' (e - t') (fun Z => 1 - pp d (t' + (e - t')) Z) Y := by
      refine Ev_mono hd0 hd1 (e - t') t' Y _ _ h3 h4 (fun Z hZ0 hZ => ?_)
      have hZe : Z ≤ e := by omega
      simp only [hFdef]
      rw [if_pos ⟨le_trans h3 hZ0, hZe⟩, hte]
    refine le_trans hFle (le_trans (phase_three hk hd0 hd1 hδpos hδ (e - t') t' Y h3 h4) ?_)
    have hphi : phi δ (pp d t' Y) = 0 := by
      unfold phi
      rw [max_eq_left (by linarith)]
      norm_num
    rw [hphi, zero_add, hE2]
    obtain ⟨hp0, hp1⟩ := pp_mem hd0 hd1 h3 h4
    have hdec0 : 0 ≤ decay d δ t' (e - t') := by
      refine prod_nonneg fun j _ => ?_
      have : (1:ℝ) ≤ ((t' + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t' + j)
      rw [sub_nonneg, div_le_one (by linarith)]
      linarith
    have hdec : decay d δ t' (e - t') ≤ (((u:ℝ) + 2) / ((e:ℝ) + 2)) ^ (δ / 2) := by
      refine le_trans (decay_le hd0 hd1.le hδpos.le hδ ht'1 _) ?_
      rw [hte]
      apply rpow_le_rpow (by positivity) _ (by positivity)
      have : (t':ℝ) ≤ u := by exact_mod_cast h2
      gcongr
    have htail : sq_tail d t' (e - t') ≤ 1 / (s:ℝ) := by
      refine le_trans (sq_tail_le hd1.le ht'1 _) ?_
      apply one_div_le_one_div_of_le
      · exact_mod_cast hs1
      · exact_mod_cast h1
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left htail (by positivity))
    calc decay d δ t' (e - t') * (1 - pp d t' Y) ≤ decay d δ t' (e - t') * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) hdec0
      _ ≤ _ := by rw [mul_one]; exact hdec
  have hmid : ∀ Y : ℕ, 1 ≤ Y → Y ≤ s →
      Ev k d s (e - s) F Y ≤ (if (Y:ℝ) - d < K then 1 else 0) + (E1 + E2) := by
    intro Y h1 h2
    split
    · have : Ev k d s (e - s) F Y ≤ 1 :=
        le_trans (Ev_mono hd0 hd1 (e - s) s Y F (fun _ => 1) h1 h2 (fun Z _ _ => hF1 Z))
          (le_of_eq (Ev_const d 1 (e - s) s Y))
      linarith
    · rename_i hYK
      rw [zero_add]
      have hsplit := split_at (k := k) (δ := δ) (B := E2) hd0 hd1 F hF1 hE20 e (u - s) s Y h1 h2
        (by omega) (fun t' Z a1 a2 a3 a4 a5 => hthree t' Z a1 (by omega) a3 a4 a5)
      have hG := phase_two (k := k) hd0 hd1 ha haL hδpos hδ hκ hK hcB (u - s) s Y h1 h2
        (not_lt.1 hYK)
      have hsu' : s + (u - s) = u := by omega
      rw [hsu'] at hG
      have hGle : GG k d δ s (u - s) Y ≤ E1 := by
        refine le_trans hG ?_
        obtain ⟨hp0, _⟩ := pp_mem hd0 hd1 h1 h2
        have hpa : pp d s Y ^ (-a) ≤ (((s:ℝ) + 1 - d) / K) ^ a := by
          rw [rpow_neg hp0.le, ← inv_rpow hp0.le]
          apply rpow_le_rpow (inv_nonneg.2 hp0.le) _ ha.le
          unfold pp
          rw [inv_div]
          exact div_le_div_of_nonneg_left hbs.le hK (not_lt.1 hYK)
        have h3 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpa (rpow_nonneg hbs.le (a * (κ - 1))))
          (div_nonneg (rpow_nonneg hδpos.le a) (rpow_nonneg hbu.le (a * (κ - 1))))
        refine le_trans h3 (le_of_eq ?_)
        rw [hE1]
        have e1 : a * κ = a * (κ - 1) + a := by ring
        rw [e1, rpow_add hbs, div_rpow hbs.le hK.le, div_rpow hδpos.le hK.le]
        ring
      linarith
  have hsemi : Ev k d m (e - m) F 1 = Ev k d m (s - m) (Ev k d s (e - s) F) 1 := by
    have h1 : e - m = (s - m) + (e - s) := by omega
    have h2 : m + (s - m) = s := by omega
    rw [h1, Ev_add, h2]
  have hdom : Ev k d m (s - m) (Ev k d s (e - s) F) 1
      ≤ Ev k d m (s - m) (fun Y => (if (Y:ℝ) - d < K then 1 else 0) + (E1 + E2)) 1 := by
    refine Ev_mono hd0 hd1 (s - m) m 1 _ _ le_rfl hm (fun Y hY hYs => ?_)
    exact hmid Y hY (by omega)
  rw [Ev_add_fun, Ev_const] at hdom
  have h1 := phase_one (k := k) hd0 hd1 ha haL hδ0 hc0 hK hcA hm hms hKm
  rw [add_assoc]
  exact le_trans hstart (hsemi ▸ le_trans hdom (add_le_add h1 le_rfl))

/-! ## Too little checking: the share of sound nodes vanishes -/

noncomputable def gw (k N : ℕ) : ℝ := ∏ j : Fin N, ∏ _i : Fin k, ((j.val : ℝ) + 1)⁻¹

lemma gw_nonneg (k N : ℕ) : 0 ≤ gw k N :=
  prod_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity

lemma sum_gw (k N : ℕ) : ∑ _g : Par k N, gw k N = 1 := by
  unfold gw
  rw [← Fintype.prod_sum (fun (j : Fin N) (_r : Fin k → Fin (j.val + 1)) =>
    ∏ _i : Fin k, ((j.val : ℝ) + 1)⁻¹)]
  refine prod_eq_one fun j _ => ?_
  rw [← Fintype.prod_sum (fun (_i : Fin k) (_v : Fin (j.val + 1)) => ((j.val : ℝ) + 1)⁻¹)]
  refine prod_eq_one fun i _ => ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

lemma weight_nonneg {d e : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (g : Par k N) (c : Chk k N) (f : Flw N) : 0 ≤ weight d e g c f := by
  have hbw : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ b, 0 ≤ bw p b := by
    intro p h0 h1 b
    unfold bw; split <;> linarith
  refine mul_nonneg (mul_nonneg (gw_nonneg k N) ?_) ?_
  · exact prod_nonneg fun _ _ => prod_nonneg fun _ _ => hbw d hd0 hd1 _
  · exact prod_nonneg fun _ _ => hbw e he0 he1 _

lemma sum_weight (d e : ℝ) (g : Par k N) :
    ∑ c : Chk k N, ∑ f : Flw N, weight d e g c f = gw k N := by
  have h1 : ∑ f : Flw N, ∏ j, bw e (f j) = 1 := by
    rw [sum_coins_prod (fun _ b => bw e b)]
    simp [sum_bw, bw]
  have h2 : ∑ c : Chk k N, ∏ j, ∏ i, bw d (c j i) = 1 := by
    rw [sum_chk_prod (fun _ _ b => bw d b)]
    simp [sum_bw, bw]
  unfold weight
  simp_rw [← mul_sum, h1, mul_one, ← mul_sum, h2, mul_one]
  rfl

/-- The expectation of the constant `1` is `1`: the weights form a probability. -/
lemma Ex_one (k N : ℕ) (d e : ℝ) : Ex k N d e (fun _ _ _ => 1) = 1 := by
  unfold Ex
  simp_rw [mul_one, sum_weight]
  exact sum_gw k N

lemma Ex_mono {d e : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    {F G : Par k N → Chk k N → Flw N → ℝ} (h : ∀ g c f, F g c f ≤ G g c f) :
    Ex k N d e F ≤ Ex k N d e G :=
  sum_le_sum fun g _ => sum_le_sum fun c _ => sum_le_sum fun f _ =>
    mul_le_mul_of_nonneg_left (h g c f) (weight_nonneg hd0 hd1 he0 he1 g c f)

lemma Ex_sum {ι : Type*} (S : Finset ι) (d e : ℝ) (F : ι → Par k N → Chk k N → Flw N → ℝ) :
    Ex k N d e (fun g c f => ∑ i ∈ S, F i g c f) = ∑ i ∈ S, Ex k N d e (F i) := by
  unfold Ex
  simp_rw [mul_sum, sum_comm (t := S)]

lemma Ex_add (d e : ℝ) (F G : Par k N → Chk k N → Flw N → ℝ) :
    Ex k N d e (fun g c f => F g c f + G g c f) = Ex k N d e F + Ex k N d e G := by
  unfold Ex
  simp_rw [mul_add, sum_add_distrib]

lemma Ex_const_mul (d e a : ℝ) (F : Par k N → Chk k N → Flw N → ℝ) :
    Ex k N d e (fun g c f => a * F g c f) = a * Ex k N d e F := by
  unfold Ex
  simp_rw [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma Qm_nonneg {d : ℝ} (hd1 : d ≤ 1) (m : ℕ) : 0 ≤ Qm k N d m := by
  refine prod_nonneg fun j _ => ?_
  split
  · apply pow_nonneg
    rw [sub_nonneg, div_le_one (by positivity)]
    have : (0:ℝ) ≤ j.val := Nat.cast_nonneg _
    linarith
  · exact zero_le_one

lemma Qm_range (k N : ℕ) (d : ℝ) (m : ℕ) :
    Qm k N d m = ∏ j ∈ range N, if m ≤ j then (1 - d / ((j:ℝ) + 1)) ^ k else 1 :=
  Fin.prod_univ_eq_prod_range (fun j => if m ≤ j then (1 - d / ((j:ℝ) + 1)) ^ k else 1) N

lemma Qm_le_one {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (m : ℕ) : Qm k N d m ≤ 1 := by
  refine Finset.prod_le_one₀ (fun j _ => ?_) (fun j _ => ?_)
  all_goals
    have h0 : (0:ℝ) ≤ j.val := Nat.cast_nonneg _
    have h1 : 0 ≤ 1 - d / ((j.val : ℝ) + 1) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have h2 : 1 - d / ((j.val : ℝ) + 1) ≤ 1 := by
      have : 0 ≤ d / ((j.val : ℝ) + 1) := by positivity
      linarith
    split
  · exact pow_nonneg h1 _
  · exact zero_le_one
  · exact pow_le_one₀ h1 h2
  · exact le_rfl

lemma Qm_ge {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    ((m:ℝ) / N) ^ (d * k) ≤ Qm k N d m := by
  rw [Qm_range]
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  induction N, hmN using Nat.le_induction with
  | base =>
    rw [div_self hm0.ne', one_rpow]
    refine le_of_eq (prod_eq_one fun j hj => ?_).symm
    rw [mem_range] at hj
    rw [if_neg (by omega)]
  | succ N hN ih =>
    have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    rw [prod_range_succ, if_pos hN]
    have h1 : ((N:ℝ) / (N + 1)) ^ d ≤ 1 - d / ((N:ℝ) + 1) := by
      have h2 : (1 + -(1 / ((N:ℝ) + 1))) ^ d ≤ 1 + d * -(1 / ((N:ℝ) + 1)) := by
        apply rpow_one_add_le_one_add_mul_self _ hd0 hd1
        apply neg_le_neg
        rw [div_le_one (by positivity)]
        linarith
      have h3 : 1 + -(1 / ((N:ℝ) + 1)) = (N:ℝ) / (N + 1) := by field_simp; ring
      have h4 : 1 + d * -(1 / ((N:ℝ) + 1)) = 1 - d / ((N:ℝ) + 1) := by ring
      rwa [h3, h4] at h2
    have h5 : ((m:ℝ) / ((N + 1 : ℕ) : ℝ)) ^ (d * k)
        = ((m:ℝ) / N) ^ (d * k) * (((N:ℝ) / (N + 1)) ^ d) ^ k := by
      rw [← rpow_natCast (((N:ℝ) / (N + 1)) ^ d) k, ← rpow_mul (by positivity),
        ← mul_rpow (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
    rw [h5]
    exact mul_le_mul ih (pow_le_pow_left₀ (rpow_nonneg (by positivity) _) h1 k)
      (pow_nonneg (rpow_nonneg (by positivity) _) _)
      (le_trans (rpow_nonneg (by positivity) _) ih)

open Classical in
noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> norm_num
lemma ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> norm_num
lemma ind_pos {p : Prop} (h : p) : ind p = 1 := by unfold ind; rw [if_pos h]
lemma ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := by unfold ind; rw [if_neg h]

lemma Ex_flawed' {d e : ℝ} (hd : d ≤ 1) {m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) (F : Par k N → ℝ) :
    Ex k N d e (fun g c f => ind (flawed g c f m) * F g)
      = e * Qm k N d m * Pm k N d m F := by
  unfold ind
  exact Ex_flawed hd hm hmN F

/-- Two nodes are flawed with probability at most the product. -/
lemma Ex_two {d e : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) {m m' : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m')
    (hmN : m ≤ N) (hmN' : m' ≤ N) (hne : m ≠ m') :
    Ex k N d e (fun g c f => ind (flawed g c f m) * ind (flawed g c f m'))
      ≤ (e * Qm k N d m) * (e * Qm k N d m') := by
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin N, j0.val + 1 = m := ⟨⟨m - 1, by omega⟩, by simp; omega⟩
  obtain ⟨j1, hj1⟩ : ∃ j1 : Fin N, j1.val + 1 = m' := ⟨⟨m' - 1, by omega⟩, by simp; omega⟩
  have hj01 : j0 ≠ j1 := fun h => hne (by rw [← hj0, ← hj1, h])
  have hind : ∀ (g : Par k N) (c : Chk k N) (f : Flw N),
      ind (flawed g c f m) * ind (flawed g c f m')
      = (∏ j, if j = j0 ∨ j = j1 then (if f j then (1:ℝ) else 0) else 1)
        * ∏ j, ∏ i, (if (g j i).val = m ∨ (g j i).val = m' then (if c j i then 0 else 1)
            else 1) := by
    intro g c f
    by_cases h : flawed g c f m ∧ flawed g c f m'
    · rw [ind_pos h.1, ind_pos h.2, mul_one]
      obtain ⟨⟨⟨a, ha, hfa⟩, hca⟩, ⟨⟨b, hb, hfb⟩, hcb⟩⟩ := h
      have ea : a = j0 := Fin.ext (by omega)
      have eb : b = j1 := Fin.ext (by omega)
      subst ea eb
      rw [prod_eq_one, prod_eq_one, mul_one]
      · intro j _
        refine prod_eq_one fun i _ => ?_
        by_cases h1 : (g j i).val = m ∨ (g j i).val = m'
        · have : c j i = false := h1.elim (hca j i) (hcb j i)
          simp [h1, this]
        · simp [h1]
      · intro j _
        by_cases h1 : j = a ∨ j = b
        · rw [if_pos h1]
          rcases h1 with h1 | h1 <;> subst h1 <;> simp [hfa, hfb]
        · rw [if_neg h1]
    · have lhs : ind (flawed g c f m) * ind (flawed g c f m') = 0 := by
        by_cases h1 : flawed g c f m
        · rw [ind_neg (fun h2 => h ⟨h1, h2⟩), mul_zero]
        · rw [ind_neg h1, zero_mul]
      rw [lhs]
      symm
      rw [mul_eq_zero]
      by_contra hc
      push Not at hc
      obtain ⟨c1, c2⟩ := hc
      rw [Finset.prod_ne_zero_iff] at c1 c2
      have hf0 : f j0 = true := by
        have := c1 j0 (mem_univ _)
        simpa using this
      have hf1 : f j1 = true := by
        have := c1 j1 (mem_univ _)
        simpa using this
      have hcc : ∀ j i, (g j i).val = m ∨ (g j i).val = m' → c j i = false := by
        intro j i h1
        have h2 := c2 j (mem_univ _)
        rw [Finset.prod_ne_zero_iff] at h2
        have := h2 i (mem_univ _)
        rw [if_pos h1] at this
        simpa using this
      exact h ⟨⟨⟨j0, hj0, hf0⟩, fun j i h1 => hcc j i (Or.inl h1)⟩,
        ⟨⟨j1, hj1, hf1⟩, fun j i h1 => hcc j i (Or.inr h1)⟩⟩
  have hsum : Ex k N d e (fun g c f => ind (flawed g c f m) * ind (flawed g c f m'))
      = e ^ 2 * ∑ g : Par k N, gw k N
          * ∏ j, ∏ i, (if (g j i).val = m ∨ (g j i).val = m' then 1 - d else 1) := by
    unfold Ex
    rw [mul_sum]
    refine sum_congr rfl fun g _ => ?_
    have key : ∀ (c : Chk k N) (f : Flw N),
        weight d e g c f * (ind (flawed g c f m) * ind (flawed g c f m'))
        = gw k N
          * (∏ j, ∏ i, bw d (c j i) * (if (g j i).val = m ∨ (g j i).val = m'
              then (if c j i then 0 else 1) else 1))
          * ∏ j, bw e (f j) * (if j = j0 ∨ j = j1 then (if f j then 1 else 0) else 1) := by
      intro c f
      rw [hind]
      unfold weight gw
      simp only [prod_mul_distrib]
      ring
    simp_rw [key, ← mul_sum, ← sum_mul, ← mul_sum]
    rw [sum_chk_prod (fun j i b => bw d b * (if (g j i).val = m ∨ (g j i).val = m'
        then (if b then 0 else 1) else 1)),
      sum_coins_prod (fun j b => bw e b * (if j = j0 ∨ j = j1 then (if b then 1 else 0) else 1))]
    have h1 : ∀ j : Fin N,
        ∑ b : Bool, bw e b * (if j = j0 ∨ j = j1 then (if b then 1 else 0) else 1)
        = (if j = j0 then e else 1) * (if j = j1 then e else 1) := by
      intro j
      by_cases a : j = j0
      · subst a; simp [hj01, bw]
      · by_cases b : j = j1
        · subst b; simp [a, bw]
        · simp [a, b, bw]
    have h2 : ∀ (j : Fin N) (i : Fin k),
        ∑ b : Bool, bw d b * (if (g j i).val = m ∨ (g j i).val = m'
          then (if b then 0 else 1) else 1)
        = if (g j i).val = m ∨ (g j i).val = m' then 1 - d else 1 := by
      intro j i
      by_cases h : (g j i).val = m ∨ (g j i).val = m' <;> simp [h, bw]
    simp_rw [h1, h2]
    rw [prod_mul_distrib, prod_ite_eq' univ j0, if_pos (mem_univ _),
      prod_ite_eq' univ j1, if_pos (mem_univ _)]
    ring
  rw [hsum]
  have hle : ∑ g : Par k N, gw k N
      * ∏ j, ∏ i, (if (g j i).val = m ∨ (g j i).val = m' then 1 - d else 1)
      ≤ Qm k N d m * Qm k N d m' := by
    have e1 : ∑ g : Par k N, gw k N
        * ∏ j, ∏ i, (if (g j i).val = m ∨ (g j i).val = m' then 1 - d else 1)
        = ∏ j : Fin N, ∏ _i : Fin k, ∑ v : Fin (j.val + 1),
          ((j.val : ℝ) + 1)⁻¹ * (if v.val = m ∨ v.val = m' then 1 - d else 1) := by
      have : ∀ j : Fin N, (∏ _i : Fin k, ∑ v : Fin (j.val + 1),
          ((j.val : ℝ) + 1)⁻¹ * (if v.val = m ∨ v.val = m' then 1 - d else 1))
          = ∑ r : Fin k → Fin (j.val + 1), ∏ i, (((j.val : ℝ) + 1)⁻¹
            * (if (r i).val = m ∨ (r i).val = m' then 1 - d else 1)) := by
        intro j
        exact Fintype.prod_sum (fun (_ : Fin k) (v : Fin (j.val + 1)) =>
          ((j.val : ℝ) + 1)⁻¹ * (if v.val = m ∨ v.val = m' then 1 - d else 1))
      simp_rw [this]
      rw [Fintype.prod_sum (fun (j : Fin N) (r : Fin k → Fin (j.val + 1)) =>
        ∏ i, (((j.val : ℝ) + 1)⁻¹ * (if (r i).val = m ∨ (r i).val = m' then 1 - d else 1)))]
      refine sum_congr rfl fun g _ => ?_
      unfold gw
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun j _ => (prod_mul_distrib).symm
    rw [e1]
    unfold Qm
    rw [← prod_mul_distrib]
    have hv : ∀ j : Fin N, (∑ v : Fin (j.val + 1),
        ((j.val : ℝ) + 1)⁻¹ * (if v.val = m ∨ v.val = m' then 1 - d else 1))
        = 1 - (if m ≤ j.val then d / ((j.val : ℝ) + 1) else 0)
            - (if m' ≤ j.val then d / ((j.val : ℝ) + 1) else 0) := by
      intro j
      have hsplit : ∀ v : Fin (j.val + 1),
          ((j.val : ℝ) + 1)⁻¹ * (if v.val = m ∨ v.val = m' then 1 - d else 1)
          = ((j.val : ℝ) + 1)⁻¹ - (if v.val = m then d * ((j.val : ℝ) + 1)⁻¹ else 0)
            - (if v.val = m' then d * ((j.val : ℝ) + 1)⁻¹ else 0) := by
        intro v
        by_cases a : v.val = m
        · have : v.val ≠ m' := by omega
          simp [a, this, hne]; ring
        · by_cases b : v.val = m'
          · simp [b, Ne.symm hne]; ring
          · simp [a, b]
      have hcount : ∀ x : ℕ, (∑ v : Fin (j.val + 1),
          (if v.val = x then d * ((j.val : ℝ) + 1)⁻¹ else 0))
          = if x ≤ j.val then d / ((j.val : ℝ) + 1) else 0 := by
        intro x
        rw [Fin.sum_univ_eq_sum_range (fun v => if v = x then d * ((j.val : ℝ) + 1)⁻¹ else 0),
          sum_ite_eq' (range (j.val + 1))]
        simp only [mem_range, Nat.lt_succ_iff, div_eq_mul_inv]
      simp_rw [hsplit]
      rw [sum_sub_distrib, sum_sub_distrib, hcount, hcount]
      congr 2
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact mul_inv_cancel₀ (by positivity)
    refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
    · refine prod_nonneg fun _ _ => sum_nonneg fun v _ => mul_nonneg (by positivity) ?_
      split <;> linarith
    · simp only [prod_const, card_univ, Fintype.card_fin]
      have hfac : (if m ≤ j.val then (1 - d / ((j.val : ℝ) + 1)) ^ k else 1)
          * (if m' ≤ j.val then (1 - d / ((j.val : ℝ) + 1)) ^ k else 1)
          = ((1 - (if m ≤ j.val then d / ((j.val : ℝ) + 1) else 0))
              * (1 - (if m' ≤ j.val then d / ((j.val : ℝ) + 1) else 0))) ^ k := by
        rw [mul_pow]
        split <;> split <;> simp
      rw [hfac]
      refine pow_le_pow_left₀ (sum_nonneg fun v _ => mul_nonneg (by positivity)
        (by split <;> linarith)) ?_ k
      rw [hv]
      have h0 : ∀ x : ℕ, 0 ≤ (if x ≤ j.val then d / ((j.val : ℝ) + 1) else 0) := by
        intro x; split
        · positivity
        · exact le_rfl
      nlinarith [mul_nonneg (h0 m) (h0 m')]
  calc _ ≤ e ^ 2 * (Qm k N d m * Qm k N d m') :=
        mul_le_mul_of_nonneg_left hle (sq_nonneg e)
    _ = _ := by ring

/-- The second moment step: if `n` reaches each node of `W` with probability near one, then `n`
is rarely sound. -/
lemma sound_le {d e η : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (W : Finset ℕ) (hW : ∀ m ∈ W, 1 ≤ m ∧ m ≤ N) (n : ℕ) (hη1 : η ≤ 1)
    (h : ∀ m ∈ W, Pm k N d m (fun g => if reach g m n then 0 else 1) ≤ η)
    (hμ : 0 < ∑ m ∈ W, e * Qm k N d m) :
    Ex k N d e (fun g c f => ind (sound g c f n))
      ≤ 1 - (1 - η) ^ 2 * (∑ m ∈ W, e * Qm k N d m) / ((∑ m ∈ W, e * Qm k N d m) + 1) := by
  set μ := ∑ m ∈ W, e * Qm k N d m with hμdef
  set Z : Par k N → Chk k N → Flw N → ℝ :=
    fun g c f => ∑ m ∈ W, ind (flawed g c f m) * ind (reach g m n = true) with hZ
  set P := Ex k N d e (fun g c f => ind (0 < Z g c f)) with hP
  have hd1' : d ≤ 1 := hd1.le
  have hZ0 : ∀ g c f, 0 ≤ Z g c f := fun g c f =>
    sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)
  have h1 : Ex k N d e (fun g c f => ind (sound g c f n)) + P ≤ 1 := by
    rw [hP, ← Ex_add, ← Ex_one k N d e]
    refine Ex_mono hd0 hd1' he0 he1 fun g c f => ?_
    by_cases hz : 0 < Z g c f
    · have : ¬ sound g c f n := by
        intro hs
        refine absurd hz (not_lt.2 (le_of_eq (sum_eq_zero fun m _ => ?_)))
        by_cases hr : reach g m n = true
        · rw [ind_neg (hs m hr), zero_mul]
        · rw [ind_neg hr, mul_zero]
      rw [ind_neg this, ind_pos hz, zero_add]
    · rw [ind_neg hz, add_zero]; exact ind_le_one _
  have hEZ : (1 - η) * μ ≤ Ex k N d e Z := by
    rw [hZ, Ex_sum, hμdef, mul_sum]
    refine sum_le_sum fun m hm => ?_
    obtain ⟨m1, mN⟩ := hW m hm
    rw [Ex_flawed' hd1' m1 mN (fun g => ind (reach g m n = true)), mul_comm (1 - η)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg he0 (Qm_nonneg hd1' m))
    have e1 : Pm k N d m (fun g => ind (reach g m n = true))
        + Pm k N d m (fun g => if reach g m n then 0 else 1) = 1 := by
      unfold Pm
      rw [← sum_add_distrib]
      refine Eq.trans ?_ (sum_qw (k := k) (N := N) hd1' m1)
      refine sum_congr rfl fun g _ => ?_
      by_cases hr : reach g m n = true
      · simp only [ind_pos hr, if_pos hr]; ring
      · simp only [ind_neg hr, if_neg hr]; ring
    have := h m hm
    linarith
  have hEZ2 : Ex k N d e (fun g c f => Z g c f ^ 2) ≤ μ ^ 2 + μ := by
    have hpt : ∀ g c f, Z g c f ^ 2
        ≤ ∑ m ∈ W, ∑ m' ∈ W, ind (flawed g c f m) * ind (flawed g c f m') := by
      intro g c f
      rw [← sum_mul_sum, ← sq]
      refine pow_le_pow_left₀ (hZ0 g c f) (sum_le_sum fun m _ => ?_) 2
      calc _ ≤ ind (flawed g c f m) * 1 :=
            mul_le_mul_of_nonneg_left (ind_le_one _) (ind_nonneg _)
        _ = _ := mul_one _
    refine le_trans (Ex_mono hd0 hd1' he0 he1 hpt) ?_
    rw [Ex_sum]
    simp_rw [Ex_sum]
    have hb : ∀ m ∈ W, ∀ m' ∈ W,
        Ex k N d e (fun g c f => ind (flawed g c f m) * ind (flawed g c f m'))
        ≤ (e * Qm k N d m) * (e * Qm k N d m')
          + (if m = m' then e * Qm k N d m else 0) := by
      intro m hm m' hm'
      obtain ⟨m1, mN⟩ := hW m hm
      obtain ⟨m1', mN'⟩ := hW m' hm'
      by_cases hmm : m = m'
      · subst hmm
        rw [if_pos rfl]
        have e1 : (fun (g : Par k N) (c : Chk k N) (f : Flw N) =>
              ind (flawed g c f m) * ind (flawed g c f m))
            = fun g c f => ind (flawed g c f m) * (fun _ => (1:ℝ)) g := by
          funext g c f
          by_cases hf : flawed g c f m
          · simp [ind_pos hf]
          · simp [ind_neg hf]
        rw [e1, Ex_flawed' hd1' m1 mN]
        have : Pm k N d m (fun _ => 1) = 1 := by
          unfold Pm; simp_rw [mul_one]; exact sum_qw hd1' m1
        rw [this, mul_one]
        have := mul_nonneg (mul_nonneg he0 (Qm_nonneg (k := k) (N := N) hd1' m))
          (mul_nonneg he0 (Qm_nonneg (k := k) (N := N) hd1' m))
        linarith
      · rw [if_neg hmm, add_zero]
        exact Ex_two hd0 hd1 m1 m1' mN mN' hmm
    refine le_trans (sum_le_sum fun m hm => sum_le_sum fun m' hm' => hb m hm m' hm') ?_
    simp_rw [sum_add_distrib]
    rw [sq, hμdef, sum_mul_sum]
    refine add_le_add le_rfl (le_of_eq (sum_congr rfl fun m hm => ?_))
    rw [sum_ite_eq, if_pos hm]
  have hCS : (Ex k N d e Z) ^ 2 ≤ P * Ex k N d e (fun g c f => Z g c f ^ 2) := by
    set t := Ex k N d e Z with ht
    set s := Ex k N d e (fun g c f => Z g c f ^ 2) with hs
    have key : ∀ l : ℝ, 0 ≤ P * (l * l) + (-(2 * t)) * l + s := by
      intro l
      have h0 : Ex k N d e (fun _ _ _ => 0) ≤ Ex k N d e (fun g c f =>
          (l * l) * ind (0 < Z g c f) + ((-(2 * l)) * Z g c f + Z g c f ^ 2)) := by
        refine Ex_mono hd0 hd1' he0 he1 fun g c f => ?_
        by_cases hz : 0 < Z g c f
        · rw [ind_pos hz]; nlinarith [sq_nonneg (l - Z g c f)]
        · have : Z g c f = 0 := le_antisymm (not_lt.1 hz) (hZ0 g c f)
          rw [ind_neg hz, this]; simp
      rw [Ex_add, Ex_add, Ex_const_mul, Ex_const_mul] at h0
      have z : Ex k N d e (fun _ _ _ => 0) = 0 := by simp [Ex]
      rw [z, ← hP, ← ht, ← hs] at h0
      linarith
    have := discrim_le_zero key
    unfold discrim at this
    nlinarith
  have hP0 : 0 ≤ P := by
    have h0 : Ex k N d e (fun _ _ _ => 0) ≤ P := by
      rw [hP]; exact Ex_mono hd0 hd1' he0 he1 fun g c f => ind_nonneg _
    have z : Ex k N d e (fun _ _ _ => 0) = 0 := by simp [Ex]
    rwa [z] at h0
  have h2 : (1 - η) ^ 2 * μ / (μ + 1) ≤ P := by
    rw [div_le_iff₀ (by linarith)]
    have h3 : ((1 - η) * μ) ^ 2 ≤ P * (μ ^ 2 + μ) :=
      le_trans (pow_le_pow_left₀ (mul_nonneg (by linarith) hμ.le) hEZ 2)
        (le_trans hCS (mul_le_mul_of_nonneg_left hEZ2 hP0))
    have h4 : ((1 - η) ^ 2 * μ) * μ ≤ (P * (μ + 1)) * μ := by nlinarith
    exact le_of_mul_le_mul_right h4 hμ
  linarith

/-- The choice of the exponents and small constants. -/
lemma constants {k : ℕ} {d : ℝ} (hk : 2 ≤ k) (hd0 : 0 ≤ d) (hd : d < 1 - 1 / (k:ℝ)) :
    ∃ c0 κ θ σ β β' K δ : ℝ, 1 < c0 ∧ 1 < κ ∧ 0 < θ ∧ θ < σ ∧ d * k < θ * (d * k + 1) ∧
      0 < σ ∧ σ * κ < β * (κ - 1) ∧ σ < β ∧ β < β' ∧ β' < 1 ∧ 0 < K ∧ 0 < δ ∧ δ ≤ 1 ∧
      δ * log (1 + 1 / (1 - d)) ≤ 2 ∧
      c0 ≤ rr (1 - d) * ((k:ℝ) * (1 - δ) ^ (k - 1)) * (1 - δ * log (1 + 1 / (1 - d)) / 2) ∧
      κ ≤ K / (K + 1) * ((k:ℝ) * (1 - δ) ^ (k - 1)) * (1 - δ * log (1 + 1 / (1 - d)) / 2) := by
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hd1 : d < 1 := by
    have : (0:ℝ) < 1 / k := by positivity
    linarith
  have h1d : 1 / (k:ℝ) < 1 - d := by linarith
  have hrr : 1 < rr (1 - d) * k := by
    have h2 : rr (1 / (k:ℝ)) ≤ rr (1 - d) := rr_mono (by positivity) h1d.le
    have h3 : rr (1 / (k:ℝ)) * k = log (1 + k) := by
      unfold rr
      rw [one_div_one_div]
      field_simp
    have h4 : 1 < log (1 + (k:ℝ)) := by
      rw [lt_log_iff_exp_lt (by positivity)]
      have := exp_one_lt_d9
      linarith
    have := mul_le_mul_of_nonneg_right h2 hk0.le
    linarith
  obtain ⟨c0, hc1, hc2⟩ := exists_between hrr
  have hθ : d * k / (d * k + 1) < ((k:ℝ) - 1) / k := by
    rw [div_lt_div_iff₀ (by positivity) hk0]
    have : d * k < k - 1 := by
      have := mul_lt_mul_of_pos_right hd hk0
      have e : (1 - 1 / (k:ℝ)) * k = k - 1 := by field_simp
      linarith
    nlinarith
  obtain ⟨θ, hθ1, hθ2⟩ := exists_between hθ
  have hθ0 : 0 < θ := lt_of_le_of_lt (by positivity) hθ1
  have hθd : d * k < θ * (d * k + 1) := by
    rwa [div_lt_iff₀ (by positivity)] at hθ1
  have h1θ : 0 < 1 - θ := by
    have : ((k:ℝ) - 1) / k < 1 := by rw [div_lt_one hk0]; linarith
    linarith
  have hκ : 1 / (1 - θ) < k := by
    rw [div_lt_iff₀ h1θ]
    have := mul_lt_mul_of_pos_right hθ2 hk0
    have e : ((k:ℝ) - 1) / k * k = k - 1 := by field_simp
    nlinarith
  obtain ⟨κ, hκ1, hκ2⟩ := exists_between hκ
  have hκ1' : 1 < κ := by
    refine lt_of_le_of_lt ?_ hκ1
    rw [le_div_iff₀ h1θ]; linarith
  have hκ0 : 0 < κ := by linarith
  have hσ : θ < (κ - 1) / κ := by
    rw [lt_div_iff₀ hκ0]
    rw [div_lt_iff₀ h1θ] at hκ1
    nlinarith
  obtain ⟨σ, hσ1, hσ2⟩ := exists_between hσ
  have hσ0 : 0 < σ := by linarith
  have hβ : σ * κ / (κ - 1) < 1 := by
    rw [div_lt_one (by linarith)]
    rwa [lt_div_iff₀ hκ0] at hσ2
  obtain ⟨β, hβ1, hβ2⟩ := exists_between hβ
  obtain ⟨β', hβ'1, hβ'2⟩ := exists_between hβ2
  have hσβ : σ * κ < β * (κ - 1) := by rwa [div_lt_iff₀ (by linarith)] at hβ1
  set K := 2 * κ / (k - κ) with hK
  have hK0 : 0 < K := div_pos (by linarith) (by linarith)
  have hKk : κ < K / (K + 1) * k := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
    have : K * (k - κ) = 2 * κ := by
      rw [hK]; exact div_mul_cancel₀ _ (by linarith : (k:ℝ) - κ ≠ 0)
    nlinarith
  set L := log (1 + 1 / (1 - d)) with hL
  have hlim : ∀ C : ℝ, Tendsto (fun x : ℝ => C * ((k:ℝ) * (1 - x) ^ (k - 1)) * (1 - x * L / 2))
      (𝓝[>] 0) (𝓝 (C * k)) := by
    intro C
    have hcont : Continuous (fun x : ℝ => C * ((k:ℝ) * (1 - x) ^ (k - 1)) * (1 - x * L / 2)) := by
      fun_prop
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  have hA := (hlim (rr (1 - d))).eventually_const_lt hc2
  have hB := (hlim (K / (K + 1))).eventually_const_lt hKk
  have hC : ∀ᶠ x : ℝ in 𝓝[>] 0, x ≤ 1 ∧ x * L ≤ 2 := by
    have h1 : ∀ᶠ x : ℝ in 𝓝 0, x < 1 := eventually_lt_nhds one_pos
    have h2 : ∀ᶠ x : ℝ in 𝓝 0, x * L < 2 := by
      have hcont : Continuous (fun x : ℝ => x * L) := by fun_prop
      have := hcont.tendsto 0
      rw [zero_mul] at this
      exact this.eventually_lt_const two_pos
    exact ((h1.and h2).filter_mono nhdsWithin_le_nhds).mono fun x hx => ⟨hx.1.le, hx.2.le⟩
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨δ, ⟨⟨hδA, hδB⟩, hδC⟩, hδ0⟩ := (((hA.and hB).and hC).and hpos).exists
  exact ⟨c0, κ, θ, σ, β, β', K, δ, hc1, hκ1', hθ0, hσ1, hθd, hσ0, hσβ,
    lt_of_mul_lt_mul_right (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (by linarith : κ - 1 ≤ κ) hσ0.le) hσβ |> fun h => by
        have h' : σ * (κ - 1) < β * (κ - 1) := lt_of_le_of_lt
          (mul_le_mul_of_nonneg_left (by linarith : κ - 1 ≤ κ) hσ0.le) hσβ
        exact h') (by linarith : (0:ℝ) ≤ κ - 1),
    hβ'1, hβ'2, hK0, hδ0, hδC.1, hδC.2, hδA.le, hδB.le⟩

lemma floor_ge_half {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h1 := Nat.lt_floor_add_one x
  have h2 : (1:ℝ) ≤ (⌊x⌋₊ : ℝ) := by
    exact_mod_cast Nat.le_floor (by exact_mod_cast hx : ((1:ℕ):ℝ) ≤ x)
  linarith

lemma tendsto_natpow {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => (N:ℝ) ^ a) atTop atTop :=
  (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop

lemma tendsto_natpow_neg {a : ℝ} (ha : a < 0) :
    Tendsto (fun N : ℕ => (N:ℝ) ^ a) atTop (𝓝 0) := by
  have := (tendsto_rpow_neg_atTop (show 0 < -a by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [Function.comp_def] using this

/-- **Too little checking.** For `d < 1 - 1/k` the expected number of sound nodes is `o(N)`. -/
theorem vanishing_share {k : ℕ} {d e : ℝ} (hk : 2 ≤ k) (hd0 : 0 ≤ d) (hd : d < 1 - 1 / (k:ℝ))
    (he0 : 0 < e) (he1 : e < 1) :
    Tendsto (fun N : ℕ => ES k N d e / N) atTop (𝓝 0) := by
  obtain ⟨c0, κ, θ, σ, β, β', K, δ, hc0, hκ, hθ0, hθσ, hθd, hσ0, hσβ, hσβ2, hββ', hβ'1,
    hK, hδ0, hδ1, hδL, hcA, hcB⟩ := constants hk hd0 hd
  have hd1 : d < 1 := by
    have : (0:ℝ) ≤ 1 / k := by positivity
    linarith
  have hβ0 : 0 < β := by linarith
  have hβ'0 : 0 < β' := by linarith
  set C1 : ℝ := (K / (1 - d)) ^ δ * 4 ^ (δ * c0) with hC1
  set C2 : ℝ := (δ / K) ^ δ * (2 ^ (δ * κ) / (2⁻¹) ^ (δ * (κ - 1))) with hC2
  set η : ℕ → ℝ := fun N => C1 * (N:ℝ) ^ ((θ - σ) * (δ * c0))
      + C2 * (N:ℝ) ^ (σ * (δ * κ) - β * (δ * (κ - 1)))
      + (3 ^ (δ / 2) * (N:ℝ) ^ ((β - β') * (δ / 2)) + 8 / δ ^ 2 * (N:ℝ) ^ (-σ)) with hη
  have hηlim : Tendsto η atTop (𝓝 0) := by
    have h1 := (tendsto_natpow_neg (a := (θ - σ) * (δ * c0))
      (mul_neg_of_neg_of_pos (by linarith) (by positivity))).const_mul C1
    have h2 := (tendsto_natpow_neg (a := σ * (δ * κ) - β * (δ * (κ - 1)))
      (by nlinarith [mul_lt_mul_of_pos_left hσβ hδ0])).const_mul C2
    have h3 := (tendsto_natpow_neg (a := (β - β') * (δ / 2))
      (mul_neg_of_neg_of_pos (by linarith) (by positivity))).const_mul (3 ^ (δ / 2))
    have h4 := (tendsto_natpow_neg (a := -σ) (by linarith)).const_mul (8 / δ ^ 2)
    have := (h1.add h2).add (h3.add h4)
    simpa using this
  set W : ℕ → Finset ℕ := fun N => Ioc (⌊(N:ℝ) ^ θ⌋₊ / 2) ⌊(N:ℝ) ^ θ⌋₊ with hW
  set μ : ℕ → ℝ := fun N => ∑ m ∈ W N, e * Qm k N d m with hμ
  set ρ : ℕ → ℝ := fun N => 1 - (1 - η N) ^ 2 * (1 - (μ N + 1)⁻¹) with hρ
  -- eventual size conditions
  have ev1 : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
  have evθ : ∀ᶠ N : ℕ in atTop, 8 ≤ (N:ℝ) ^ θ := (tendsto_natpow hθ0).eventually_ge_atTop 8
  have evθK : ∀ᶠ N : ℕ in atTop, 4 * (K / δ) ≤ (N:ℝ) ^ θ :=
    (tendsto_natpow hθ0).eventually_ge_atTop _
  have evσ : ∀ᶠ N : ℕ in atTop, 2 ≤ (N:ℝ) ^ (σ - θ) :=
    (tendsto_natpow (by linarith)).eventually_ge_atTop 2
  have evβ : ∀ᶠ N : ℕ in atTop, 2 ≤ (N:ℝ) ^ (β - σ) :=
    (tendsto_natpow (by linarith)).eventually_ge_atTop 2
  have evβ' : ∀ᶠ N : ℕ in atTop, 4 ≤ (N:ℝ) ^ (β' - β) :=
    (tendsto_natpow (by linarith)).eventually_ge_atTop 4
  have evη : ∀ᶠ N : ℕ in atTop, η N < 1 := hηlim.eventually_lt_const one_pos
  have evμ1 : Tendsto μ atTop atTop := by
    have hexp : 0 < θ * (d * k + 1) - d * k := by linarith
    have hlow := (tendsto_natpow hexp).const_mul_atTop
      (show 0 < e * ((4:ℝ)⁻¹ ^ (d * k + 1)) by positivity)
    refine tendsto_atTop_mono' atTop ?_ hlow
    filter_upwards [ev1, evθ] with N hN hθN
    have hN0 : (0:ℝ) < N := by exact_mod_cast hN
    set M := ⌊(N:ℝ) ^ θ⌋₊ with hM
    have hMhalf : (N:ℝ) ^ θ / 2 ≤ M := floor_ge_half (by linarith)
    have hθ1 : θ ≤ 1 := by linarith
    have hMN : M ≤ N := by
      refine Nat.floor_le_of_le ?_
      calc (N:ℝ) ^ θ ≤ (N:ℝ) ^ (1:ℝ) :=
            rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hθ1
        _ = N := rpow_one _
    set y : ℝ := (N:ℝ) ^ θ / 4 with hy
    have hy0 : 0 < y := by positivity
    have hterm : ∀ m ∈ W N, e * (y / N) ^ (d * k) ≤ e * Qm k N d m := by
      intro m hm
      simp only [hW, mem_Ioc, ← hM] at hm
      have m1 : 1 ≤ m := by omega
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (Qm_ge hd0 hd1.le m1 (by omega))) he0.le
      refine rpow_le_rpow (div_nonneg hy0.le hN0.le) ?_ (by positivity)
      apply div_le_div_of_nonneg_right _ hN0.le
      have : M ≤ 2 * m := by omega
      have : (M:ℝ) ≤ 2 * m := by exact_mod_cast this
      rw [hy]; linarith
    have hcard : y ≤ ((W N).card : ℝ) := by
      simp only [hW, ← hM, Nat.card_Ioc]
      have : M ≤ 2 * (M - M / 2) := by omega
      have : (M:ℝ) ≤ 2 * ((M - M / 2 : ℕ) : ℝ) := by exact_mod_cast this
      rw [hy]; linarith
    have hsum := card_nsmul_le_sum (W N) _ _ hterm
    rw [nsmul_eq_mul] at hsum
    refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right hcard
      (mul_nonneg he0.le (rpow_nonneg (div_nonneg hy0.le hN0.le) _))) hsum)
    apply le_of_eq
    have e1 : (N:ℝ) ^ (θ * (d * k + 1) - d * k) = ((N:ℝ) ^ θ) ^ (d * k + 1) / (N:ℝ) ^ (d * k) := by
      rw [rpow_sub hN0, rpow_mul hN0.le]
    have e2 : y ^ (d * k + 1) = ((N:ℝ) ^ θ) ^ (d * k + 1) * (4:ℝ)⁻¹ ^ (d * k + 1) := by
      rw [hy, div_eq_mul_inv, mul_rpow (by positivity) (by positivity)]
    have e3 : y * (e * (y / N) ^ (d * k)) = e * (y ^ (d * k + 1) / (N:ℝ) ^ (d * k)) := by
      rw [div_rpow hy0.le hN0.le, rpow_add hy0, rpow_one]
      ring
    rw [e3, e2, e1]
    ring
  have hρlim : Tendsto ρ atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => (μ N + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 evμ1)
    have h2 := (((tendsto_const_nhds (x := (1:ℝ))).sub hηlim).pow 2).mul
      ((tendsto_const_nhds (x := (1:ℝ))).sub h1)
    have h3 := (tendsto_const_nhds (x := (1:ℝ))).sub h2
    simpa using h3
  -- the bound on each late node
  have hnode : ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, ⌊(N:ℝ) ^ β'⌋₊ ≤ n → n ≤ N →
      Ex k N d e (fun g c f => ind (sound g c f n)) ≤ ρ N := by
    filter_upwards [ev1, evθ, evθK, evσ, evβ, evβ', evη, evμ1.eventually_gt_atTop 0]
      with N hN hθN hθK hσθ hβσ hβ'β hηN hμN
    intro n hn hnN
    have hN0 : (0:ℝ) < N := by exact_mod_cast hN
    have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
    set M := ⌊(N:ℝ) ^ θ⌋₊ with hM
    set s := ⌊(N:ℝ) ^ σ⌋₊ with hs
    set u := ⌊(N:ℝ) ^ β⌋₊ with hu
    have hsplit : ∀ a b : ℝ, (N:ℝ) ^ a = (N:ℝ) ^ b * (N:ℝ) ^ (a - b) := by
      intro a b
      rw [← rpow_add hN0]; congr 1; ring
    have h2θσ : 2 * (N:ℝ) ^ θ ≤ (N:ℝ) ^ σ := by
      rw [hsplit σ θ, mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left hσθ (rpow_nonneg hN0.le _)
    have h2σβ : 2 * (N:ℝ) ^ σ ≤ (N:ℝ) ^ β := by
      rw [hsplit β σ, mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left hβσ (rpow_nonneg hN0.le _)
    have h4ββ' : 4 * (N:ℝ) ^ β ≤ (N:ℝ) ^ β' := by
      rw [hsplit β' β, mul_comm (4:ℝ)]
      exact mul_le_mul_of_nonneg_left hβ'β (rpow_nonneg hN0.le _)
    have hsge : (N:ℝ) ^ σ / 2 ≤ s := floor_ge_half (by linarith [rpow_nonneg hN0.le θ])
    have huge : (N:ℝ) ^ β / 2 ≤ u := floor_ge_half (by linarith [rpow_nonneg hN0.le θ])
    have hMle : (M:ℝ) ≤ (N:ℝ) ^ θ := Nat.floor_le (rpow_nonneg hN0.le _)
    have hsle : (s:ℝ) ≤ (N:ℝ) ^ σ := Nat.floor_le (rpow_nonneg hN0.le _)
    have hule : (u:ℝ) ≤ (N:ℝ) ^ β := Nat.floor_le (rpow_nonneg hN0.le _)
    have hnge : (N:ℝ) ^ β' < (n:ℝ) + 1 := by
      have h1 := Nat.lt_floor_add_one ((N:ℝ) ^ β')
      have h2 : (⌊(N:ℝ) ^ β'⌋₊ : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hMs : M ≤ s := Nat.floor_le_floor (by linarith [rpow_nonneg hN0.le θ])
    have hsu : s ≤ u := Nat.floor_le_floor (by linarith [rpow_nonneg hN0.le σ])
    have hun : u + 1 ≤ n := by
      have : (u:ℝ) + 1 < n := by linarith [rpow_nonneg hN0.le σ]
      exact_mod_cast this.le
    have hmem : ∀ m ∈ W N, 1 ≤ m ∧ m ≤ M := by
      intro m hm
      simp only [hW, mem_Ioc, ← hM] at hm
      omega
    have hMhalf : (N:ℝ) ^ θ / 2 ≤ M := floor_ge_half (by linarith)
    have hreach : ∀ m ∈ W N, Pm k N d m (fun g => if reach g m n then 0 else 1) ≤ η N := by
      intro m hm
      obtain ⟨m1, mM⟩ := hmem m hm
      have hm2 : M ≤ 2 * m := by
        simp only [hW, mem_Ioc, ← hM] at hm
        omega
      have hm4 : (N:ℝ) ^ θ / 4 ≤ m := by
        have : (M:ℝ) ≤ 2 * m := by exact_mod_cast hm2
        linarith
      obtain ⟨t, ht⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
      have hmt : m ≤ t := by omega
      rw [Pm_reach_horizon hd1.le m1 hnN (fun b => if b then 0 else 1), ht,
        Pm_notReach hd1.le m1 hmt]
      have hmr : (1:ℝ) ≤ m := by exact_mod_cast m1
      have hbm : 0 < (m:ℝ) + 1 - d := by linarith
      have hKm : K / ((m:ℝ) + 1 - d) ≤ δ := by
        rw [div_le_iff₀ hbm]
        have h1 : K / δ ≤ (m:ℝ) + 1 - d := by linarith
        rw [div_le_iff₀ hδ0] at h1
        linarith
      refine le_trans (key_bound hk hd0 hd1 hδ0 hδL hδ0 hδ1 hδ1 hc0.le hκ.le hK hcA hcB m1
        (le_trans mM hMs) hsu (by omega : u ≤ t) hKm) ?_
      have hs0 : 0 < (s:ℝ) := lt_of_lt_of_le (by positivity) hsge
      have hbs : 0 < (s:ℝ) + 1 - d := by linarith
      have hbu : 0 < (u:ℝ) + 1 - d := by
        have : (0:ℝ) ≤ u := Nat.cast_nonneg _
        linarith
      have hmle : (m:ℝ) ≤ (N:ℝ) ^ θ := le_trans (by exact_mod_cast mM) hMle
      simp only [hη]
      refine add_le_add (add_le_add ?_ ?_) (add_le_add ?_ ?_)
      · have hratio : ((m:ℝ) + 1 - d) / ((s:ℝ) + 1 - d) ≤ 4 * (N:ℝ) ^ (θ - σ) := by
          rw [div_le_iff₀ hbs]
          have h1 : (m:ℝ) + 1 - d ≤ 2 * (N:ℝ) ^ θ := by linarith
          have h2 : 4 * (N:ℝ) ^ (θ - σ) * ((N:ℝ) ^ σ / 2) = 2 * (N:ℝ) ^ θ := by
            rw [hsplit θ σ]; ring
          have h3 : (N:ℝ) ^ σ / 2 ≤ (s:ℝ) + 1 - d := by linarith
          have h4 := mul_le_mul_of_nonneg_left h3
            (show 0 ≤ 4 * (N:ℝ) ^ (θ - σ) by positivity)
          linarith
        have h5 := rpow_le_rpow (div_nonneg hbm.le hbs.le) hratio
          (show 0 ≤ δ * c0 by positivity)
        rw [mul_rpow (by norm_num) (rpow_nonneg hN0.le _), ← rpow_mul hN0.le] at h5
        rw [hC1, mul_assoc]
        exact mul_le_mul_of_nonneg_left h5 (rpow_nonneg (div_nonneg hK.le (by linarith)) _)
      · have h1 : (s:ℝ) + 1 - d ≤ 2 * (N:ℝ) ^ σ := by linarith [rpow_nonneg hN0.le θ]
        have h2 : (N:ℝ) ^ β * 2⁻¹ ≤ (u:ℝ) + 1 - d := by linarith
        have h3 := rpow_le_rpow hbs.le h1 (show 0 ≤ δ * κ by positivity)
        have hκ1 : 0 ≤ δ * (κ - 1) := mul_nonneg hδ0.le (by linarith)
        have h4 := rpow_le_rpow (mul_nonneg (rpow_nonneg hN0.le β) (by norm_num)) h2 hκ1
        rw [mul_rpow (by norm_num) (rpow_nonneg hN0.le _), ← rpow_mul hN0.le] at h3
        rw [mul_rpow (rpow_nonneg hN0.le _) (by norm_num), ← rpow_mul hN0.le] at h4
        have h5 := div_le_div₀ (mul_nonneg (rpow_nonneg (by norm_num) _)
          (rpow_nonneg hN0.le _)) h3
          (mul_pos (rpow_pos_of_pos hN0 _) (rpow_pos_of_pos (by norm_num) _)) h4
        rw [hC2, mul_assoc]
        refine mul_le_mul_of_nonneg_left (le_trans h5 (le_of_eq ?_))
          (rpow_nonneg (div_nonneg hδ0.le hK.le) _)
        rw [rpow_sub hN0]
        have := (rpow_pos_of_pos hN0 (β * (δ * (κ - 1)))).ne'
        have := (rpow_pos_of_pos (show (0:ℝ) < 2⁻¹ by norm_num) (δ * (κ - 1))).ne'
        field_simp
      · have htn : (t:ℝ) + 1 = n := by exact_mod_cast ht.symm
        have hratio : ((u:ℝ) + 2) / ((t:ℝ) + 2) ≤ 3 * (N:ℝ) ^ (β - β') := by
          have ht0 : (0:ℝ) ≤ t := Nat.cast_nonneg _
          rw [div_le_iff₀ (by linarith)]
          have h1 : (u:ℝ) + 2 ≤ 3 * (N:ℝ) ^ β := by linarith [rpow_nonneg hN0.le σ]
          have h2 : (N:ℝ) ^ β' ≤ (t:ℝ) + 2 := by linarith
          have h3 : 3 * (N:ℝ) ^ (β - β') * (N:ℝ) ^ β' = 3 * (N:ℝ) ^ β := by
            rw [hsplit β β']; ring
          have h4 := mul_le_mul_of_nonneg_left h2
            (show 0 ≤ 3 * (N:ℝ) ^ (β - β') by positivity)
          linarith
        have h5 := rpow_le_rpow (by positivity) hratio (show 0 ≤ δ / 2 by positivity)
        rwa [mul_rpow (by norm_num) (rpow_nonneg hN0.le _), ← rpow_mul hN0.le] at h5
      · have h1 : 1 / (s:ℝ) ≤ 2 * (N:ℝ) ^ (-σ) := by
          have h2 := one_div_le_one_div_of_le (by positivity : 0 < (N:ℝ) ^ σ / 2) hsge
          refine le_trans h2 (le_of_eq ?_)
          rw [rpow_neg hN0.le, one_div_div, div_eq_mul_inv]
        have h3 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 4 / δ ^ 2 by positivity)
        refine le_trans h3 (le_of_eq (by ring))
    have hWN : ∀ m ∈ W N, 1 ≤ m ∧ m ≤ N := fun m hm =>
      ⟨(hmem m hm).1, by have := (hmem m hm).2; omega⟩
    have h := sound_le hd0 hd1 he0.le he1.le (W N) hWN n hηN.le hreach hμN
    refine le_trans h (le_of_eq ?_)
    simp only [hρ, hμ]
    have h0 : (∑ m ∈ W N, e * Qm k N d m) + 1 ≠ 0 := by
      have : 0 < ∑ m ∈ W N, e * Qm k N d m := hμN
      linarith
    field_simp
    ring
  -- sum over the nodes
  have hbound : ∀ᶠ N : ℕ in atTop, ES k N d e / N
      ≤ (N:ℝ) ^ (β' - 1) + (N:ℝ)⁻¹ + (1 + (N:ℝ)⁻¹) * ρ N := by
    filter_upwards [hnode, ev1, evμ1.eventually_gt_atTop 0] with N h hN hμN
    have hN0 : (0:ℝ) < N := by exact_mod_cast hN
    set L := ⌊(N:ℝ) ^ β'⌋₊ with hL
    have hρ0 : 0 ≤ ρ N := by
      have hLN : L ≤ N := by
        refine Nat.floor_le_of_le ?_
        calc (N:ℝ) ^ β' ≤ (N:ℝ) ^ (1:ℝ) :=
              rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hβ'1.le
          _ = N := rpow_one _
      refine le_trans ?_ (h N hLN le_rfl)
      have h0 : Ex k N d e (fun _ _ _ => 0) ≤ Ex k N d e (fun g c f => ind (sound g c f N)) :=
        Ex_mono hd0 hd1.le he0.le he1.le fun _ _ _ => ind_nonneg _
      have z : Ex k N d e (fun _ _ _ => 0) = 0 := by simp [Ex]
      rwa [z] at h0
    have hES : ES k N d e = ∑ n ∈ range (N + 1), Ex k N d e (fun g c f => ind (sound g c f n)) := by
      unfold ES
      rw [← Ex_sum]
      rfl
    have hterm : ∀ n ∈ range (N + 1), Ex k N d e (fun g c f => ind (sound g c f n))
        ≤ (if n < L then 1 else 0) + ρ N := by
      intro n hn
      rw [mem_range] at hn
      split
      · have : Ex k N d e (fun g c f => ind (sound g c f n)) ≤ 1 := by
          rw [← Ex_one k N d e]
          exact Ex_mono hd0 hd1.le he0.le he1.le fun _ _ _ => ind_le_one _
        linarith
      · rw [zero_add]
        exact h n (by omega) (by omega)
    have h1 := sum_le_sum hterm
    rw [sum_add_distrib, ← hES, sum_const, card_range, nsmul_eq_mul, sum_boole] at h1
    have h2 : (((range (N + 1)).filter (fun n => n < L)).card : ℝ) ≤ (N:ℝ) ^ β' + 1 := by
      have h3 : ((range (N + 1)).filter (fun n => n < L)) ⊆ range L := by
        intro n hn
        rw [mem_filter] at hn
        exact mem_range.2 hn.2
      have h4 := card_le_card h3
      rw [card_range] at h4
      have h5 : (L:ℝ) ≤ (N:ℝ) ^ β' := Nat.floor_le (rpow_nonneg hN0.le _)
      have h6 : (((range (N + 1)).filter (fun n => n < L)).card : ℝ) ≤ L := by exact_mod_cast h4
      linarith
    push_cast at h1
    rw [div_le_iff₀ hN0, rpow_sub hN0, rpow_one]
    have e1 : ((N:ℝ) ^ β' / N + (N:ℝ)⁻¹ + (1 + (N:ℝ)⁻¹) * ρ N) * N
        = (N:ℝ) ^ β' + 1 + ((N:ℝ) + 1) * ρ N := by
      field_simp
    rw [e1]
    linarith
  have hlim : Tendsto (fun N : ℕ => (N:ℝ) ^ (β' - 1) + (N:ℝ)⁻¹ + (1 + (N:ℝ)⁻¹) * ρ N)
      atTop (𝓝 0) := by
    have h1 := tendsto_natpow_neg (a := β' - 1) (by linarith)
    have h2 : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have := (h1.add h2).add (((tendsto_const_nhds (x := (1:ℝ))).add h2).mul hρlim)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun N => ?_) hbound
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  unfold ES
  have h0 : Ex k N d e (fun _ _ _ => 0) ≤ Ex k N d e soundCount :=
    Ex_mono hd0 hd1.le he0.le he1.le fun g c f => by
      unfold soundCount
      exact sum_nonneg fun n _ => by split <;> norm_num
  have z : Ex k N d e (fun _ _ _ => 0) = 0 := by simp [Ex]
  rwa [z] at h0

/-! ## Enough checking: sound knowledge grows in proportion -/

lemma sum_rpow_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (n : ℕ) :
    ∑ m ∈ range n, ((m:ℝ) + 1) ^ (-α) ≤ (n:ℝ) ^ (1 - α) / (1 - α) := by
  have h1α : 0 < 1 - α := by linarith
  induction n with
  | zero => simp [zero_rpow h1α.ne']
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    set y : ℝ := (n:ℝ) + 1 with hy
    have hy0 : 0 < y := by positivity
    have hn : (n:ℝ) = y - 1 := by rw [hy]; ring
    have hy1 : 1 ≤ y := by
      have : (0:ℝ) ≤ n := Nat.cast_nonneg _
      linarith
    have key : (n:ℝ) ^ (1 - α) ≤ y ^ (1 - α) - (1 - α) * y ^ (-α) := by
      have h2 : (1 + -(1 / y)) ^ (1 - α) ≤ 1 + (1 - α) * -(1 / y) := by
        apply rpow_one_add_le_one_add_mul_self _ h1α.le (by linarith)
        apply neg_le_neg
        rw [div_le_one hy0]
        exact hy1
      have h3 : (n:ℝ) = y * (1 + -(1 / y)) := by
        rw [hn]; field_simp; ring
      have h4 : 0 ≤ 1 + -(1 / y) := by
        have : 1 / y ≤ 1 := by rw [div_le_one hy0]; exact hy1
        linarith
      rw [h3, mul_rpow hy0.le h4]
      refine le_trans (mul_le_mul_of_nonneg_left h2 (rpow_nonneg hy0.le _)) (le_of_eq ?_)
      have : y ^ (-α) = y ^ (1 - α) / y := by
        rw [eq_div_iff hy0.ne', ← rpow_add_one hy0.ne']
        congr 1; ring
      rw [this]; ring
    refine le_trans (add_le_add ih le_rfl) ?_
    rw [div_add' _ _ _ h1α.ne', div_le_div_iff_of_pos_right h1α]
    nlinarith

/-- Mean number of descendants. -/
lemma mean_bound {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) {m t : ℕ} (hm : 1 ≤ m) (hmt : m ≤ t) :
    Ev k d m (t - m) (fun X => (X:ℝ) - d) 1
      ≤ (1 - d) * ∏ r ∈ Ico m t, (1 + (k:ℝ) / ((r:ℝ) + 1 - d)) := by
  have hfac : ∀ r : ℕ, 1 ≤ r → 0 ≤ 1 + (k:ℝ) / ((r:ℝ) + 1 - d) := by
    intro r hr
    have := den_pos hd1.le hr
    positivity
  set W : ℕ → ℕ → ℝ := fun r X =>
    ((X:ℝ) - d) * ∏ j ∈ Ico r t, (1 + (k:ℝ) / ((j:ℝ) + 1 - d)) with hW
  have h := Ev_super (k := k) hd0 hd1 W (t - m) m 1 le_rfl hm (by
    intro r Y hr hrt hY hYr
    have hrt' : r < t := by omega
    have hr1 : 1 ≤ r := le_trans hm hr
    obtain ⟨hp0, hp1⟩ := pp_mem hd0 hd1 hY hYr
    have hb := den_pos hd1.le hr1
    have hYr1 : (1:ℝ) ≤ Y := by exact_mod_cast hY
    set P := ∏ j ∈ Ico (r + 1) t, (1 + (k:ℝ) / ((j:ℝ) + 1 - d)) with hP
    have hP0 : 0 ≤ P := prod_nonneg fun j hj => hfac j (by rw [mem_Ico] at hj; omega)
    have hsplit : ∏ j ∈ Ico r t, (1 + (k:ℝ) / ((j:ℝ) + 1 - d))
        = (1 + (k:ℝ) / ((r:ℝ) + 1 - d)) * P := by
      rw [prod_eq_prod_Ico_succ_bot hrt']
    have e1 : T1 k d r (W (r + 1)) Y = (((Y:ℝ) - d) + HH k d r Y) * P := by
      unfold T1
      simp only [hW, ← hP]
      push_cast
      ring
    have hH : HH k d r Y ≤ k * pp d r Y := by
      have := one_add_mul_le_pow (show -2 ≤ -(pp d r Y) by linarith) k
      unfold HH
      have e : (1 + -(pp d r Y)) = 1 - pp d r Y := by ring
      rw [e] at this
      linarith
    rw [e1]
    simp only [hW]
    rw [hsplit, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans (add_le_add le_rfl hH) (le_of_eq ?_)) hP0
    unfold pp
    ring)
  have e : m + (t - m) = t := by omega
  rw [e] at h
  have e2 : W t = fun X : ℕ => (X:ℝ) - d := by
    funext X; simp [hW]
  rw [e2] at h
  simpa [hW] using h

lemma reach_prob {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) {m t : ℕ} (hm : 1 ≤ m) (hmt : m ≤ t) :
    Pm k (t + 1) d m (fun g => ind (reach g m (t + 1) = true))
      ≤ k * ((1 - d) * ∏ r ∈ Ico m t, (1 + (k:ℝ) / ((r:ℝ) + 1 - d))) / ((t:ℝ) + 1 - d) := by
  have hb := den_pos hd1.le (le_trans hm hmt)
  have h1 : Pm k (t + 1) d m (fun g => ind (reach g m (t + 1) = true))
      = 1 - Ev k d m (t - m) (fun X => (1 - pp d t X) ^ k) 1 := by
    rw [← Pm_notReach hd1.le hm hmt]
    unfold Pm
    rw [eq_sub_iff_add_eq, ← sum_add_distrib]
    refine Eq.trans (sum_congr rfl fun g _ => ?_) (sum_qw (k := k) (N := t + 1) hd1.le hm)
    by_cases hr : reach g m (t + 1) = true
    · simp only [ind_pos hr, if_pos hr]; ring
    · simp only [ind_neg hr, if_neg hr]; ring
  have h2 : Ev k d m (t - m) (fun _ => 1) 1
      ≤ Ev k d m (t - m) (fun X => (1 - pp d t X) ^ k
          + ((k:ℝ) / ((t:ℝ) + 1 - d)) * ((X:ℝ) - d)) 1 := by
    refine Ev_mono hd0 hd1 (t - m) m 1 _ _ le_rfl hm (fun Y hY hYt => ?_)
    have hYt' : Y ≤ t := by omega
    obtain ⟨hp0, hp1⟩ := pp_mem hd0 hd1 hY hYt'
    have := one_add_mul_le_pow (show -2 ≤ -(pp d t Y) by linarith) k
    have e : (1 + -(pp d t Y)) = 1 - pp d t Y := by ring
    rw [e] at this
    have e2 : (k:ℝ) / ((t:ℝ) + 1 - d) * ((Y:ℝ) - d) = k * pp d t Y := by
      unfold pp; ring
    rw [e2]; linarith
  rw [Ev_const, Ev_add_fun, Ev_const_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left (mean_bound (k := k) hd0 hd1 hm hmt)
    (show 0 ≤ (k:ℝ) / ((t:ℝ) + 1 - d) by positivity)
  rw [h1]
  refine le_trans (show _ ≤ (k:ℝ) / ((t:ℝ) + 1 - d)
      * Ev k d m (t - m) (fun X => (X:ℝ) - d) 1 by linarith) (le_trans h3 (le_of_eq ?_))
  ring

/-- The expected number of flawed nodes that node `n` reaches, itself excluded. -/
lemma ancestors_bound {d : ℝ} (hk : 1 ≤ k) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hα : (k:ℝ) * (1 - d) < 1) {n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
    ∑ m ∈ Ico 1 n, Qm k N d m * Pm k N d m (fun g => ind (reach g m n = true))
      ≤ 2 * k * (1 - d) / (1 - k * (1 - d)) := by
  set α := (k:ℝ) * (1 - d) with hαdef
  have hα0 : 0 ≤ α := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h1α : 0 < 1 - α := by linarith
  have h1d : 0 < 1 - d := by linarith
  have hB0 : 0 ≤ 2 * k * (1 - d) / (1 - α) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) h1d.le) h1α.le
  rcases eq_or_lt_of_le hn with h1 | h2
  · subst h1
    simpa using hB0
  obtain ⟨t, ht⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  have hnr : (2:ℝ) ≤ n := by exact_mod_cast h2
  have hbn : 0 < (n:ℝ) - d := by linarith
  have htn : (t:ℝ) + 1 - d = (n:ℝ) - d := by rw [ht]; push_cast; ring
  set C : ℝ := k * (1 - d) * (n:ℝ) ^ α / ((n:ℝ) - d) with hC
  have hC0 : 0 ≤ C := div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h1d.le)
    (rpow_nonneg (Nat.cast_nonneg _) _)) hbn.le
  have hterm : ∀ m ∈ Ico 1 n, Qm k N d m * Pm k N d m (fun g => ind (reach g m n = true))
      ≤ C * (m:ℝ) ^ (-α) := by
    intro m hm
    rw [mem_Ico] at hm
    obtain ⟨m1, mn⟩ := hm
    have mt : m ≤ t := by omega
    have hmr : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hhor : Pm k N d m (fun g => ind (reach g m n = true))
        = Pm k n d m (fun g => ind (reach g m n = true)) :=
      Pm_reach_horizon hd1.le m1 hnN (fun b => ind (b = true))
    have hP0 : 0 ≤ Pm k N d m (fun g => ind (reach g m n = true)) :=
      sum_nonneg fun g _ => mul_nonneg (qw_nonneg hd1.le m1 g) (ind_nonneg _)
    have hP : Pm k N d m (fun g => ind (reach g m n = true))
        ≤ k * ((1 - d) * ∏ r ∈ Ico m t, (1 + (k:ℝ) / ((r:ℝ) + 1 - d))) / ((n:ℝ) - d) := by
      rw [hhor, ← htn, ht]
      exact reach_prob hd0 hd1 m1 mt
    have hfacle : ∀ j : ℕ, 0 ≤ 1 - d / ((j:ℝ) + 1) ∧ 1 - d / ((j:ℝ) + 1) ≤ 1 := by
      intro j
      have h0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
      constructor
      · rw [sub_nonneg, div_le_one (by positivity)]; linarith
      · have : 0 ≤ d / ((j:ℝ) + 1) := by positivity
        linarith
    have hQ : Qm k N d m ≤ ∏ r ∈ Ico m t, (1 - d / ((r:ℝ) + 1)) ^ k := by
      rw [Qm_range]
      have hsub : Ico m t ⊆ range N := by
        intro r hr
        rw [mem_Ico] at hr
        exact mem_range.2 (by omega)
      rw [← prod_sdiff hsub]
      have e : ∏ r ∈ Ico m t, (if m ≤ r then (1 - d / ((r:ℝ) + 1)) ^ k else 1)
          = ∏ r ∈ Ico m t, (1 - d / ((r:ℝ) + 1)) ^ k :=
        prod_congr rfl fun r hr => by rw [if_pos (mem_Ico.1 hr).1]
      rw [e]
      refine mul_le_of_le_one_left (prod_nonneg fun r _ => pow_nonneg (hfacle r).1 _)
        (Finset.prod_le_one₀ (fun r _ => ?_) (fun r _ => ?_))
      · split
        · exact pow_nonneg (hfacle r).1 _
        · exact zero_le_one
      · split
        · exact pow_le_one₀ (hfacle r).1 (hfacle r).2
        · exact le_rfl
    have hQ0 : 0 ≤ Qm k N d m := Qm_nonneg hd1.le m
    have hprod : ∏ r ∈ Ico m t, ((1 - d / ((r:ℝ) + 1)) ^ k * (1 + (k:ℝ) / ((r:ℝ) + 1 - d)))
        ≤ ((n:ℝ) / m) ^ α := by
      have hstep : ∀ r ∈ Ico m t,
          (1 - d / ((r:ℝ) + 1)) ^ k * (1 + (k:ℝ) / ((r:ℝ) + 1 - d))
          ≤ exp (α * (log ((r:ℝ) + 1) - log r)) := by
        intro r hr
        have hr1 : 1 ≤ r := le_trans m1 (mem_Ico.1 hr).1
        have hrr : (1:ℝ) ≤ r := by exact_mod_cast hr1
        have hb := den_pos hd1.le hr1
        have hbern : 1 + (k:ℝ) / ((r:ℝ) + 1 - d) ≤ (1 + 1 / ((r:ℝ) + 1 - d)) ^ k := by
          have h0 : 0 ≤ 1 / ((r:ℝ) + 1 - d) := by positivity
          have := one_add_mul_le_pow (show -2 ≤ 1 / ((r:ℝ) + 1 - d) by linarith) k
          rwa [mul_one_div] at this
        have e : (1 - d / ((r:ℝ) + 1)) * (1 + 1 / ((r:ℝ) + 1 - d)) = 1 + (1 - d) / ((r:ℝ) + 1) := by
          have h1 := hb.ne'
          have h2 : (r:ℝ) + 1 ≠ 0 := by positivity
          field_simp
          ring
        have hlog : 1 / ((r:ℝ) + 1) ≤ log ((r:ℝ) + 1) - log r := by
          have h0 : (0:ℝ) < ((r:ℝ) + 1) / r := by positivity
          have := one_sub_inv_le_log_of_pos h0
          rw [log_div (by positivity) (by positivity)] at this
          have e1 : 1 - (((r:ℝ) + 1) / r)⁻¹ = 1 / ((r:ℝ) + 1) := by
            have : (r:ℝ) + 1 ≠ 0 := by positivity
            rw [inv_div]; field_simp; ring
          rwa [e1] at this
        refine le_trans (mul_le_mul_of_nonneg_left hbern (pow_nonneg (hfacle r).1 _)) ?_
        rw [← mul_pow, e]
        have h3 : 1 + (1 - d) / ((r:ℝ) + 1) ≤ exp ((1 - d) * (log ((r:ℝ) + 1) - log r)) := by
          have h4 := add_one_le_exp ((1 - d) / ((r:ℝ) + 1))
          have h5 : (1 - d) / ((r:ℝ) + 1) ≤ (1 - d) * (log ((r:ℝ) + 1) - log r) := by
            rw [div_eq_mul_one_div]
            exact mul_le_mul_of_nonneg_left hlog h1d.le
          exact le_trans (by linarith) (le_trans h4 (exp_le_exp.2 h5))
        have h6 : 0 ≤ 1 + (1 - d) / ((r:ℝ) + 1) :=
          add_nonneg zero_le_one (div_nonneg h1d.le (by positivity))
        refine le_trans (pow_le_pow_left₀ h6 h3 k) (le_of_eq ?_)
        rw [← exp_nat_mul]
        congr 1
        rw [hαdef]; ring
      have h0 : ∀ r ∈ Ico m t,
          0 ≤ (1 - d / ((r:ℝ) + 1)) ^ k * (1 + (k:ℝ) / ((r:ℝ) + 1 - d)) := by
        intro r hr
        have hb := den_pos hd1.le (le_trans m1 (mem_Ico.1 hr).1)
        exact mul_nonneg (pow_nonneg (hfacle r).1 _) (by positivity)
      refine le_trans (Finset.prod_le_prod₀ h0 hstep) ?_
      rw [← exp_sum, ← mul_sum]
      have htel : ∑ r ∈ Ico m t, (log ((r:ℝ) + 1) - log r) = log t - log m := by
        have := sum_Ico_sub (fun r : ℕ => log (r:ℝ)) mt
        simpa using this
      rw [htel, rpow_def_of_pos (div_pos (by positivity) hmr),
        log_div (by positivity) hmr.ne']
      apply exp_le_exp.2
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_right _ hα0
      have ht0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
      have : log (t:ℝ) ≤ log n := log_le_log ht0 (by exact_mod_cast (by omega : t ≤ n))
      linarith
    have h7 := mul_le_mul hQ hP hP0
      (prod_nonneg fun r _ => pow_nonneg (hfacle r).1 _)
    refine le_trans h7 ?_
    have e : (∏ r ∈ Ico m t, (1 - d / ((r:ℝ) + 1)) ^ k)
        * (k * ((1 - d) * ∏ r ∈ Ico m t, (1 + (k:ℝ) / ((r:ℝ) + 1 - d))) / ((n:ℝ) - d))
        = k * (1 - d) / ((n:ℝ) - d)
          * ∏ r ∈ Ico m t, ((1 - d / ((r:ℝ) + 1)) ^ k * (1 + (k:ℝ) / ((r:ℝ) + 1 - d))) := by
      rw [prod_mul_distrib]; ring
    rw [e]
    refine le_trans (mul_le_mul_of_nonneg_left hprod
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) h1d.le) hbn.le)) (le_of_eq ?_)
    rw [hC, div_rpow (Nat.cast_nonneg _) hmr.le, rpow_neg hmr.le]
    ring
  refine le_trans (sum_le_sum hterm) ?_
  rw [← mul_sum]
  have hsum : ∑ m ∈ Ico 1 n, (m:ℝ) ^ (-α) ≤ (n:ℝ) ^ (1 - α) / (1 - α) := by
    rw [sum_Ico_eq_sum_range]
    refine le_trans (le_of_eq (sum_congr rfl fun m _ => by push_cast; rw [add_comm]))
      (le_trans (sum_rpow_le hα0 hα (n - 1)) ?_)
    apply div_le_div_of_nonneg_right _ h1α.le
    exact rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n 1) h1α.le
  refine le_trans (mul_le_mul_of_nonneg_left hsum hC0) ?_
  have hnn : (n:ℝ) ^ α * (n:ℝ) ^ (1 - α) = n := by
    rw [← rpow_add (by positivity), add_sub_cancel, rpow_one]
  have e : C * ((n:ℝ) ^ (1 - α) / (1 - α))
      = k * (1 - d) / (1 - α) * ((n:ℝ) / ((n:ℝ) - d)) := by
    calc C * ((n:ℝ) ^ (1 - α) / (1 - α))
        = k * (1 - d) / (1 - α) * (((n:ℝ) ^ α * (n:ℝ) ^ (1 - α)) / ((n:ℝ) - d)) := by
          rw [hC]; ring
      _ = _ := by rw [hnn]
  rw [e]
  have h2n : (n:ℝ) / ((n:ℝ) - d) ≤ 2 := by
    rw [div_le_iff₀ hbn]; linarith
  refine le_trans (mul_le_mul_of_nonneg_left h2n
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) h1d.le) h1α.le)) (le_of_eq ?_)
  ring

/-- `sum over subsets`: given the draws, the flaws of different nodes are independent. -/
lemma coins_sound {d e : ℝ} (g : Par k N) (A : Finset (Fin N)) :
    ∑ c : Chk k N, ∑ f : Flw N, weight d e g c f
        * ∏ a ∈ A, (if f a = true ∧ (∀ j i, (g j i).val = a.val + 1 → c j i = false)
            then (0:ℝ) else 1)
      = gw k N * ∏ a ∈ A,
          (1 - e * ∏ j, ∏ i, (if (g j i).val = a.val + 1 then 1 - d else 1)) := by
  set C : Chk k N → Fin N → ℝ := fun c a =>
    ∏ j, ∏ i, (if (g j i).val = a.val + 1 then (if c j i then 0 else 1) else 1) with hC
  have hC1 : ∀ c a, C c a = if (∀ j i, (g j i).val = a.val + 1 → c j i = false) then 1 else 0 := by
    intro c a
    split
    · rename_i h
      refine prod_eq_one fun j _ => prod_eq_one fun i _ => ?_
      by_cases h1 : (g j i).val = a.val + 1
      · simp [h1, h j i h1]
      · simp [h1]
    · rename_i h
      push Not at h
      obtain ⟨j, i, h1, h2⟩ := h
      exact prod_eq_zero (mem_univ j) (prod_eq_zero (mem_univ i) (by simp [h1, h2]))
  have hflaw : ∀ c : Chk k N, ∑ f : Flw N, (∏ j, bw e (f j))
        * ∏ a ∈ A, (if f a = true ∧ (∀ j i, (g j i).val = a.val + 1 → c j i = false)
            then (0:ℝ) else 1)
      = ∏ a ∈ A, (1 - e * C c a) := by
    intro c
    have h1 : ∀ f : Flw N, (∏ j, bw e (f j))
          * ∏ a ∈ A, (if f a = true ∧ (∀ j i, (g j i).val = a.val + 1 → c j i = false)
              then (0:ℝ) else 1)
        = ∏ a, bw e (f a) * (if a ∈ A then
            (if f a = true ∧ (∀ j i, (g j i).val = a.val + 1 → c j i = false) then 0 else 1)
              else 1) := by
      intro f
      rw [prod_mul_distrib, prod_ite_mem, univ_inter]
    simp_rw [h1]
    rw [sum_coins_prod (fun a b => bw e b * (if a ∈ A then
        (if b = true ∧ (∀ j i, (g j i).val = a.val + 1 → c j i = false) then 0 else 1)
          else 1))]
    have h2 : ∀ a : Fin N, (∑ b : Bool, bw e b * (if a ∈ A then
          (if b = true ∧ (∀ j i, (g j i).val = a.val + 1 → c j i = false) then 0 else 1)
            else 1))
        = if a ∈ A then 1 - e * C c a else 1 := by
      intro a
      rw [hC1]
      by_cases ha : a ∈ A
      · by_cases hc : ∀ j i, (g j i).val = a.val + 1 → c j i = false
        · rw [Fintype.sum_bool, if_pos ha, if_pos ha, if_pos ha, if_pos hc,
            if_pos (show true = true ∧ _ from ⟨rfl, hc⟩), if_neg (fun h => Bool.false_ne_true h.1)]
          simp [bw]
        · rw [Fintype.sum_bool, if_pos ha, if_pos ha, if_pos ha, if_neg hc,
            if_neg (fun h => hc h.2), if_neg (fun h => Bool.false_ne_true h.1)]
          simp [bw]
      · simp [ha, bw]
    simp_rw [h2]
    rw [prod_ite_mem, univ_inter]
  have hexpand : ∀ y : Fin N → ℝ, ∏ a ∈ A, (1 - e * y a)
      = ∑ B ∈ A.powerset, (-e) ^ B.card * ∏ a ∈ B, y a := by
    intro y
    have h1 : ∀ a ∈ A, 1 - e * y a = 1 + (-e) * y a := fun a _ => by ring
    rw [prod_congr rfl h1, prod_one_add]
    exact sum_congr rfl fun B _ => by rw [prod_mul_distrib, prod_const]
  have hcheck : ∀ B : Finset (Fin N), ∑ c : Chk k N, (∏ j, ∏ i, bw d (c j i)) * ∏ a ∈ B, C c a
      = ∏ a ∈ B, ∏ j, ∏ i, (if (g j i).val = a.val + 1 then 1 - d else 1) := by
    intro B
    have hswap : ∀ F : Fin N → Fin N → Fin k → ℝ,
        ∏ a ∈ B, ∏ j, ∏ i, F a j i = ∏ j, ∏ i, ∏ a ∈ B, F a j i := by
      intro F
      rw [Finset.prod_comm]
      exact prod_congr rfl fun j _ => Finset.prod_comm
    have h1 : ∀ c : Chk k N, (∏ j, ∏ i, bw d (c j i)) * ∏ a ∈ B, C c a
        = ∏ j, ∏ i, bw d (c j i)
            * ∏ a ∈ B, (if (g j i).val = a.val + 1 then (if c j i then 0 else 1) else 1) := by
      intro c
      simp only [hC]
      rw [hswap, ← prod_mul_distrib]
      exact prod_congr rfl fun j _ => (prod_mul_distrib).symm
    simp_rw [h1]
    rw [sum_chk_prod (fun j i b => bw d b
      * ∏ a ∈ B, (if (g j i).val = a.val + 1 then (if b then 0 else 1) else 1)), hswap]
    refine prod_congr rfl fun j _ => prod_congr rfl fun i _ => ?_
    by_cases h : ∃ a ∈ B, (g j i).val = a.val + 1
    · obtain ⟨a, ha, h⟩ := h
      have huniq : ∀ F : ℝ, (∏ a' ∈ B, if (g j i).val = a'.val + 1 then F else 1) = F := by
        intro F
        rw [prod_eq_single_of_mem a ha, if_pos h]
        intro a' _ hne
        rw [if_neg]
        intro hc
        exact hne (Fin.ext (by omega))
      simp_rw [huniq]
      simp [bw]
    · push Not at h
      have hnone : ∀ F : ℝ, (∏ a' ∈ B, if (g j i).val = a'.val + 1 then F else 1) = 1 :=
        fun F => prod_eq_one fun a' ha' => by rw [if_neg (h a' ha')]
      simp_rw [hnone]
      simp [bw]
  have h1 : ∀ c : Chk k N, ∑ f : Flw N, weight d e g c f
        * ∏ a ∈ A, (if f a = true ∧ (∀ j i, (g j i).val = a.val + 1 → c j i = false)
            then (0:ℝ) else 1)
      = gw k N * ((∏ j, ∏ i, bw d (c j i)) * ∏ a ∈ A, (1 - e * C c a)) := by
    intro c
    rw [← hflaw c, mul_sum, mul_sum]
    refine sum_congr rfl fun f _ => ?_
    unfold weight gw
    ring
  simp_rw [h1]
  rw [← mul_sum]
  congr 1
  simp_rw [hexpand, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [← hcheck B, mul_sum]
  exact sum_congr rfl fun c _ => by ring

/-- **Enough checking.** For `d > 1 - 1/k` every node is sound with probability at least a
constant, so the expected number of sound nodes grows at least linearly. -/
theorem linear_growth {k : ℕ} {d e : ℝ} (hk : 1 ≤ k) (hd : 1 - 1 / (k:ℝ) < d) (hd1 : d ≤ 1)
    (he0 : 0 < e) (he1 : e < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, c * N ≤ ES k N d e := by
  have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hd0 : 0 ≤ d := by
    have : 1 / (k:ℝ) ≤ 1 := by rw [div_le_one hk0]; exact hkr
    linarith
  have hα : (k:ℝ) * (1 - d) < 1 := by
    have := mul_lt_mul_of_pos_left (show 1 - d < 1 / (k:ℝ) by linarith) hk0
    rwa [mul_one_div_cancel hk0.ne'] at this
  set B : ℝ := 2 * k * (1 - d) / (1 - k * (1 - d)) with hB
  have hB0 : 0 ≤ B := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hk0.le)
    (by linarith)) (by linarith)
  set c0 : ℝ := exp (-(e * (1 + B) / (1 - e))) with hc0
  refine ⟨c0, exp_pos _, fun N => ?_⟩
  have h1e : 0 < 1 - e := by linarith
  -- every node `n ≥ 1` is sound with probability at least `c0`
  have hnode : ∀ n : ℕ, 1 ≤ n → n ≤ N →
      c0 ≤ Ex k N d e (fun g c f => ind (sound g c f n)) := by
    intro n hn hnN
    set A : Par k N → Finset (Fin N) := fun g => univ.filter (fun a => reach g (a.val + 1) n = true)
      with hA
    set y : Par k N → Fin N → ℝ := fun g a =>
      ∏ j, ∏ i, (if (g j i).val = a.val + 1 then 1 - d else 1) with hy
    have hy01 : ∀ g a, 0 ≤ y g a ∧ y g a ≤ 1 := by
      intro g a
      have h0 : ∀ j i, 0 ≤ (if (g j i).val = a.val + 1 then 1 - d else 1) := by
        intro j i; split <;> linarith
      have h1 : ∀ j i, (if (g j i).val = a.val + 1 then 1 - d else 1) ≤ 1 := by
        intro j i; split <;> linarith
      exact ⟨prod_nonneg fun j _ => prod_nonneg fun i _ => h0 j i,
        Finset.prod_le_one₀ (fun j _ => prod_nonneg fun i _ => h0 j i)
          (fun j _ => Finset.prod_le_one₀ (fun i _ => h0 j i) (fun i _ => h1 j i))⟩
    have hsound : Ex k N d e (fun g c f => ind (sound g c f n))
        = ∑ g : Par k N, gw k N * ∏ a ∈ A g, (1 - e * y g a) := by
      unfold Ex
      refine sum_congr rfl fun g _ => ?_
      simp only [hy]
      rw [← coins_sound (d := d) (e := e) g (A g)]
      refine sum_congr rfl fun c _ => sum_congr rfl fun f _ => ?_
      congr 1
      have hflaw : ∀ a : Fin N, flawed g c f (a.val + 1)
          ↔ f a = true ∧ ∀ j i, (g j i).val = a.val + 1 → c j i = false := by
        intro a
        unfold flawed
        constructor
        · rintro ⟨⟨j, hj, h⟩, h'⟩
          have : j = a := Fin.ext (by omega)
          exact ⟨this ▸ h, h'⟩
        · exact fun h => ⟨⟨a, rfl, h.1⟩, h.2⟩
      by_cases hs : sound g c f n
      · rw [ind_pos hs]
        refine (prod_eq_one fun a ha => ?_).symm
        simp only [hA, mem_filter, mem_univ, true_and] at ha
        rw [if_neg (fun h => hs _ ha ((hflaw a).2 h))]
      · rw [ind_neg hs]
        unfold sound at hs
        push Not at hs
        obtain ⟨m, hr, hf⟩ := hs
        obtain ⟨j, hj, _⟩ := hf.1
        subst hj
        refine (prod_eq_zero (i := j) ?_ ?_).symm
        · simp only [hA, mem_filter, mem_univ, true_and]; exact hr
        · rw [if_pos ((hflaw j).1 hf)]
    set X : Par k N → ℝ := fun g => ∑ a ∈ A g, e * y g a / (1 - e) with hX
    have hexp : ∀ g, exp (-(X g)) ≤ ∏ a ∈ A g, (1 - e * y g a) := by
      intro g
      rw [hX]
      simp only
      rw [← sum_neg_distrib, exp_sum]
      refine Finset.prod_le_prod₀ (fun a _ => (exp_pos _).le) (fun a _ => ?_)
      obtain ⟨y0, y1⟩ := hy01 g a
      set z := e * y g a with hz
      have z0 : 0 ≤ z := mul_nonneg he0.le y0
      have ze : z ≤ e := by
        calc z ≤ e * 1 := mul_le_mul_of_nonneg_left y1 he0.le
          _ = e := mul_one _
      have h1z : 0 < 1 - z := by linarith
      rw [← exp_log h1z]
      apply exp_le_exp.2
      have h2 := one_sub_inv_le_log_of_pos h1z
      have h3 : 1 - (1 - z)⁻¹ = -(z / (1 - z)) := by
        have := h1z.ne'
        field_simp
        ring
      have h4 : z / (1 - z) ≤ z / (1 - e) := div_le_div_of_nonneg_left z0 h1e (by linarith)
      linarith
    have hJ : exp (∑ g : Par k N, gw k N * (-(X g))) ≤ ∑ g : Par k N, gw k N * exp (-(X g)) := by
      have := convexOn_exp.map_sum_le (t := (univ : Finset (Par k N)))
        (w := fun _ => gw k N) (p := fun g => -(X g))
        (fun _ _ => gw_nonneg k N) (sum_gw k N) (fun _ _ => Set.mem_univ _)
      simpa using this
    have hEX : ∑ g : Par k N, gw k N * X g ≤ e * (1 + B) / (1 - e) := by
      have hswap : ∑ g : Par k N, gw k N * X g
          = (e / (1 - e)) * ∑ a : Fin N, Qm k N d (a.val + 1)
              * Pm k N d (a.val + 1) (fun g => ind (reach g (a.val + 1) n = true)) := by
        have h1 : ∀ g : Par k N, gw k N * X g
            = ∑ a : Fin N, (e / (1 - e))
                * (gw k N * y g a * ind (reach g (a.val + 1) n = true)) := by
          intro g
          rw [hX]
          simp only [hA]
          rw [sum_filter, mul_sum]
          refine sum_congr rfl fun a _ => ?_
          by_cases hr : reach g (a.val + 1) n = true
          · rw [if_pos hr, ind_pos hr]; ring
          · rw [if_neg hr, ind_neg hr]; ring
        simp_rw [h1]
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [← mul_sum]
        congr 1
        unfold Pm
        rw [mul_sum]
        refine sum_congr rfl fun g _ => ?_
        have := gw_prod (N := N) (k := k) hd1 (show 1 ≤ a.val + 1 by omega) g
        simp only [hy, gw]
        rw [this]
        ring
      rw [hswap]
      set F : ℕ → ℝ := fun m => Qm k N d m * Pm k N d m (fun g => ind (reach g m n = true))
        with hF
      have hsum : ∑ a : Fin N, F (a.val + 1) ≤ 1 + B := by
        rw [Fin.sum_univ_eq_sum_range (fun a => F (a + 1)) N]
        have h1 : ∑ a ∈ range N, F (a + 1) = ∑ m ∈ Ico 1 (N + 1), F m := by
          rw [sum_Ico_eq_sum_range]
          exact sum_congr (by simp) fun a _ => by rw [add_comm]
        rw [h1, ← sum_Ico_consecutive F hn (by omega : n ≤ N + 1),
          sum_eq_sum_Ico_succ_bot (by omega : n < N + 1)]
        have hlate : ∑ m ∈ Ico (n + 1) (N + 1), F m = 0 := by
          refine sum_eq_zero fun m hm => ?_
          rw [mem_Ico] at hm
          have : Pm k N d m (fun g => ind (reach g m n = true)) = 0 := by
            refine sum_eq_zero fun g _ => ?_
            beta_reduce
            rw [ind_neg (by rw [reach_of_lt g (by omega : n < m)]; simp), mul_zero]
          simp only [hF]
          rw [this, mul_zero]
        have hself : F n ≤ 1 := by
          have h2 : Pm k N d n (fun g => ind (reach g n n = true)) = 1 := by
            refine Eq.trans (sum_congr rfl fun g _ => ?_) (sum_qw (k := k) (N := N) hd1 hn)
            beta_reduce
            rw [ind_pos (reach_self g n), mul_one]
          simp only [hF]
          rw [h2, mul_one]
          exact Qm_le_one hd0 hd1 n
        have hearly : ∑ m ∈ Ico 1 n, F m ≤ B := by
          rcases eq_or_lt_of_le hd1 with h1d | h1d
          · have : ∀ m ∈ Ico 1 n, F m = 0 := by
              intro m hm
              rw [mem_Ico] at hm
              have h3 := Ex_flawed' (k := k) (N := N) (d := d) (e := 1) hd1 hm.1 (by omega)
                (fun g => ind (reach g m n = true))
              rw [one_mul] at h3
              simp only [hF]
              rw [← h3]
              -- with full checking a reached node is never flawed
              refine sum_eq_zero fun g _ => sum_eq_zero fun c _ => sum_eq_zero fun f _ => ?_
              have : weight d 1 g c f * (ind (flawed g c f m) * ind (reach g m n = true)) = 0 := by
                by_cases hr : reach g m n = true
                swap
                · rw [ind_neg hr, mul_zero, mul_zero]
                have hex : ∃ j i, (g j i).val = m := by
                  clear h3 hsound
                  have key : ∀ n, reach g m n = true → m < n → ∃ j i, (g j i).val = m := by
                    intro n
                    induction n using Nat.strong_induction_on with
                    | _ n ih =>
                      intro h hmn
                      rw [reach] at h
                      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
                      rcases h with h | h
                      · omega
                      split at h
                      swap
                      · simp at h
                      rename_i hn'
                      simp only [decide_eq_true_eq] at h
                      obtain ⟨i, hi⟩ := h
                      have hlt := (g ⟨n - 1, hn'.2⟩ i).isLt
                      simp only at hlt
                      rcases eq_or_lt_of_le (reach_le g m _ hi) with h5 | h5
                      · exact ⟨_, i, h5.symm⟩
                      · exact ih _ (by omega) hi h5
                  exact key n hr hm.2
                obtain ⟨j, i, hji⟩ := hex
                by_cases hfl : flawed g c f m
                swap
                · rw [ind_neg hfl, zero_mul, mul_zero]
                have hc := hfl.2 j i hji
                have : weight d 1 g c f = 0 := by
                  unfold weight
                  have : ∏ j, ∏ i, bw d (c j i) = 0 :=
                    prod_eq_zero (mem_univ j) (prod_eq_zero (mem_univ i) (by simp [hc, bw, h1d]))
                  rw [this, mul_zero, zero_mul]
                rw [this, zero_mul]
              exact this
            rw [sum_eq_zero this]
            exact hB0
          · exact ancestors_bound hk hd0 h1d hα hn hnN
        rw [hlate]
        linarith
      have := mul_le_mul_of_nonneg_left hsum (div_nonneg he0.le h1e.le)
      refine le_trans this (le_of_eq ?_)
      ring
    rw [hsound, hc0]
    have h5 : -(e * (1 + B) / (1 - e)) ≤ ∑ g : Par k N, gw k N * (-(X g)) := by
      simp_rw [mul_neg, sum_neg_distrib]
      exact neg_le_neg hEX
    exact le_trans (exp_le_exp.2 h5) (le_trans hJ
      (sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hexp g) (gw_nonneg k N)))
  have hES : ES k N d e = ∑ n ∈ range (N + 1), Ex k N d e (fun g c f => ind (sound g c f n)) := by
    unfold ES
    rw [← Ex_sum]
    rfl
  rw [hES, sum_range_succ']
  have h1 := card_nsmul_le_sum (range N)
    (fun n => Ex k N d e (fun g c f => ind (sound g c f (n + 1)))) c0
    (fun n hn => hnode (n + 1) (by omega) (by rw [mem_range] at hn; omega))
  rw [card_range, nsmul_eq_mul, mul_comm] at h1
  have h2 : 0 ≤ Ex k N d e (fun g c f => ind (sound g c f 0)) := by
    have h0 : Ex k N d e (fun _ _ _ => 0) ≤ Ex k N d e (fun g c f => ind (sound g c f 0)) :=
      Ex_mono hd0 hd1 he0.le he1.le fun _ _ _ => ind_nonneg _
    have z : Ex k N d e (fun _ _ _ => 0) = 0 := by simp [Ex]
    rwa [z] at h0
  linarith

/-! ## The threshold -/

/-- **The checking threshold.** With `k ≥ 2` inputs per result and error rate `0 < e < 1`:
above `d = 1 - 1/k` the expected number of sound results grows in proportion to the number of
results; below it the expected share of sound results tends to zero. -/
theorem checking_threshold {k : ℕ} {e : ℝ} (hk : 2 ≤ k) (he0 : 0 < e) (he1 : e < 1) :
    (∀ d : ℝ, 1 - 1 / (k:ℝ) < d → d ≤ 1 → ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, c * N ≤ ES k N d e) ∧
    (∀ d : ℝ, 0 ≤ d → d < 1 - 1 / (k:ℝ) →
      Tendsto (fun N : ℕ => ES k N d e / N) atTop (𝓝 0)) :=
  ⟨fun _ hd hd1 => linear_growth (by omega) hd hd1 he0 he1,
    fun _ hd0 hd => vanishing_share hk hd0 hd he0 he1⟩

/-! ## The hypotheses are not empty -/

/-- With two inputs and error rate one half: checking 3 of 4 inputs keeps sound knowledge
growing, checking 1 of 4 does not. -/
example :
    (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, c * N ≤ ES 2 N (3/4) (1/2)) ∧
    Tendsto (fun N : ℕ => ES 2 N (1/4) (1/2) / N) atTop (𝓝 0) := by
  have h := checking_threshold (k := 2) (e := 1/2) le_rfl (by norm_num) (by norm_num)
  exact ⟨h.1 (3/4) (by norm_num) (by norm_num), h.2 (1/4) (by norm_num) (by norm_num)⟩

#print axioms checking_threshold

end CheckingThreshold
