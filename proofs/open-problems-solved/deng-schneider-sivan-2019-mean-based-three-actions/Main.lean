/-
Conjecture 11 of Deng, Schneider, Sivan (arXiv:1909.13861v2): a game with four learner
actions where the value U* is approached but attained by no finite policy of either form.
This does not disprove the supremum form of the conjecture, which the game satisfies.
Indices are 0-based: learner actions 0..3, optimizer actions 0..10.
-/
import Mathlib

namespace Conj11

/-- learner payoff column of each optimizer action -/
def vel : Fin 11 → Fin 4 → ℝ :=
  ![![0,1,-1,-1], ![-1,0,1,-1], ![1,-1,0,-1],
    ![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1],
    ![-1,0,0,0], ![0,-1,0,0], ![0,0,-1,0], ![0,0,0,-1]]

/-- optimizer payoff -/
def uO (a : Fin 11) (j : Fin 4) : ℝ := if a.val = j.val ∧ a.val < 3 then 1 else -1

structure Step where
  α : Fin 11 → ℝ
  t : ℝ
  j : Fin 4

def move (s : Step) (P : Fin 4 → ℝ) : Fin 4 → ℝ := fun k => P k + s.t * ∑ a, s.α a * vel a k

/-- `P` lies in the region S_j -/
def InRegion (j : Fin 4) (P : Fin 4 → ℝ) : Prop := ∀ k, P k ≤ P j

structure Legal (s : Step) (P : Fin 4 → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ s.α a
  sum_one : ∑ a, s.α a = 1
  t_nonneg : 0 ≤ s.t
  start : InRegion s.j P
  stop : InRegion s.j (move s P)

inductive Path : (Fin 4 → ℝ) → List Step → (Fin 4 → ℝ) → Prop
  | nil (P) : Path P [] P
  | cons {P s l Q} : Legal s P → Path (move s P) l Q → Path P (s :: l) Q

def time (l : List Step) : ℝ := (l.map (·.t)).sum
def value (s : Step) : ℝ := ∑ a, s.α a * uO a s.j
def gain (l : List Step) : ℝ := (l.map fun s => s.t * value s).sum

@[simp] lemma time_nil : time [] = 0 := rfl
@[simp] lemma gain_nil : gain [] = 0 := rfl
@[simp] lemma time_cons (s l) : time (s :: l) = s.t + time l := by simp [time]
@[simp] lemma gain_cons (s l) : gain (s :: l) = s.t * value s + gain l := by simp [gain]

/-! ### Standing assumptions of the paper -/

lemma payoffs_bounded : (∀ a k, |vel a k| ≤ 1) ∧ (∀ a j, |uO a j| ≤ 1) := by
  constructor
  · intro a k; fin_cases a <;> fin_cases k <;> simp [vel]
  · intro a j; unfold uO; split <;> simp

/-- no learner action is weakly dominated by a mixture of the others -/
lemma no_weakly_dominated (b : Fin 4) (β : Fin 4 → ℝ) (hb : β b = 0) :
    ¬ ∀ a, vel a b ≤ ∑ k, β k * vel a k := by
  intro h
  fin_cases b
  · have := h 3; simp [vel, Fin.sum_univ_four] at this hb; linarith
  · have := h 4; simp [vel, Fin.sum_univ_four] at this hb; linarith
  · have := h 5; simp [vel, Fin.sum_univ_four] at this hb; linarith
  · have := h 6; simp [vel, Fin.sum_univ_four] at this hb; linarith

/-- positive combinations of the columns give all of R^4 -/
lemma columns_span (v : Fin 4 → ℝ) :
    ∃ w : Fin 11 → ℝ, (∀ a, 0 ≤ w a) ∧ ∀ k, ∑ a, w a * vel a k = v k := by
  refine ⟨![0,0,0, max (v 0) 0, max (v 1) 0, max (v 2) 0, max (v 3) 0,
    max (-v 0) 0, max (-v 1) 0, max (-v 2) 0, max (-v 3) 0], ?_, ?_⟩
  · intro a; fin_cases a <;> simp
  · intro k
    have h : ∀ x : ℝ, max x 0 + -max (-x) 0 = x := by
      intro x; rcases le_total x 0 with hx | hx
      · rw [max_eq_right hx, max_eq_left (by linarith : (0:ℝ) ≤ -x)]; ring
      · rw [max_eq_left hx, max_eq_right (by linarith : -x ≤ 0)]; ring
    fin_cases k <;> simp [Fin.sum_univ_succ, vel] <;> exact h _

/-! ### Upper bound: U* ≤ 1 -/

lemma uO_le (a j) : uO a j ≤ 1 := (abs_le.1 (payoffs_bounded.2 a j)).2

lemma value_le {s P} (h : Legal s P) : value s ≤ 1 := by
  calc value s ≤ ∑ a, s.α a * 1 :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (uO_le _ _) (h.nonneg a)
    _ = 1 := by simp [h.sum_one]

theorem gain_le_time {P l Q} (h : Path P l Q) : gain l ≤ time l := by
  induction h with
  | nil => simp
  | cons hs _ ih =>
    have := mul_le_mul_of_nonneg_left (value_le hs) hs.t_nonneg
    simp only [gain_cons, time_cons]; linarith

/-! ### Lower bound from the origin: U* = 1 -/

def mix (a b c : Fin 11) (x y z : ℝ) : Fin 11 → ℝ :=
  fun i => (if i = a then x else 0) + (if i = b then y else 0) + (if i = c then z else 0)

lemma sum_mix (a b c x y z) (f : Fin 11 → ℝ) :
    ∑ i, mix a b c x y z i * f i = x * f a + y * f b + z * f c := by
  simp [mix, add_mul, Finset.sum_add_distrib, ite_mul]

lemma mix_nonneg {a b c x y z} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (i) :
    0 ≤ mix a b c x y z i := by
  unfold mix; split_ifs <;> linarith

lemma mix_sum (a b c x y z) : ∑ i, mix a b c x y z i = x + y + z := by
  simpa using sum_mix a b c x y z (fun _ => 1)

lemma value_mix (a b c x y z t j) :
    value ⟨mix a b c x y z, t, j⟩ = x * uO a j + y * uO b j + z * uO c j := by
  simp only [value, sum_mix]

lemma move_mix (a b c x y z t j P) :
    move ⟨mix a b c x y z, t, j⟩ P =
      fun k => P k + (t * x) * vel a k + (t * y) * vel b k + (t * z) * vel c k := by
  funext k; simp only [move, sum_mix]; ring

/-- pure step: action `a` for time `t` -/
def pure' (a : Fin 11) (t : ℝ) (j : Fin 4) : Step := ⟨mix a a a 1 0 0, t, j⟩

def cyc (s : ℝ) : ℕ → List Step
  | 0 => []
  | n+1 => pure' 0 s 0 :: pure' 1 s 1 :: pure' 2 s 2 :: cyc s n

lemma move_pure (a t j P) : move (pure' a t j) P = fun k => P k + t * vel a k := by
  funext k; simp only [move, pure', sum_mix]; ring

lemma legal_pure {a t j P} (ht : 0 ≤ t) (h1 : InRegion j P)
    (h2 : InRegion j (fun k => P k + t * vel a k)) : Legal (pure' a t j) P :=
  ⟨mix_nonneg zero_le_one le_rfl le_rfl, by simp [pure', mix_sum], ht, h1,
    by rw [move_pure]; exact h2⟩

lemma cyc_path (s : ℝ) (hs : 0 ≤ s) (n : ℕ) : ∀ h : ℝ, 0 ≤ h →
    ∃ Q, Path ![s,0,s,-h] (cyc s n) Q := by
  induction n with
  | zero => intro h _; exact ⟨_, Path.nil _⟩
  | succ n ih =>
    intro h hh
    obtain ⟨Q, hQ⟩ := ih (h + 3*s) (by linarith)
    have e1 : (fun k => ![s,0,s,-h] k + s * vel 0 k) = ![s,s,0,-h-s] := by
      funext k; fin_cases k <;> simp [vel] <;> ring
    have e2 : (fun k => ![s,s,0,-h-s] k + s * vel 1 k) = ![0,s,s,-h-2*s] := by
      funext k; fin_cases k <;> simp [vel] <;> ring
    have e3 : (fun k => ![0,s,s,-h-2*s] k + s * vel 2 k) = ![s,0,s,-(h+3*s)] := by
      funext k; fin_cases k <;> simp [vel] <;> ring
    refine ⟨Q, Path.cons (legal_pure hs ?_ ?_) ?_⟩
    · intro k; fin_cases k <;> simp <;> linarith
    · rw [e1]; intro k; fin_cases k <;> simp <;> linarith
    rw [move_pure, e1]
    refine Path.cons (legal_pure hs ?_ ?_) ?_
    · intro k; fin_cases k <;> simp <;> linarith
    · rw [e2]; intro k; fin_cases k <;> simp <;> linarith
    rw [move_pure, e2]
    refine Path.cons (legal_pure hs ?_ ?_) ?_
    · intro k; fin_cases k <;> simp <;> linarith
    · rw [e3]; intro k; fin_cases k <;> simp <;> linarith
    rw [move_pure, e3]; exact hQ

lemma cyc_time (s : ℝ) (n : ℕ) : time (cyc s n) = 3*n*s ∧ gain (cyc s n) = 3*n*s := by
  induction n with
  | zero => simp [cyc]
  | succ n ih =>
    have v : ∀ (a : Fin 11) (j : Fin 4), a.val = j.val → a.val < 3 → value (pure' a s j) = 1 := by
      intro a j h h'
      have hu : uO a j = 1 := by unfold uO; exact if_pos ⟨h, h'⟩
      simp only [value, pure', sum_mix, hu]; ring
    simp only [cyc, time_cons, gain_cons, ih.1, ih.2,
      v 0 0 rfl (by decide), v 1 1 rfl (by decide), v 2 2 rfl (by decide)]
    simp only [pure']; push_cast; constructor <;> ring

theorem sup_from_origin (ε : ℝ) (hε : 0 < ε) :
    ∃ l Q, Path 0 l Q ∧ time l = 1 ∧ 1 - ε ≤ gain l := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4/ε)
  have hd : (0:ℝ) < 3*n+2 := by positivity
  set s : ℝ := 1/(3*n+2) with hs
  have hs0 : 0 ≤ s := by positivity
  let p : Step := ⟨mix 3 5 5 (1/2) (1/2) 0, 2*s, 0⟩
  have hm : move p 0 = ![s,0,s,-0] := by
    funext k; simp only [move, p, sum_mix]
    fin_cases k <;> simp [vel] <;> ring
  obtain ⟨Q, hQ⟩ := cyc_path s hs0 n 0 le_rfl
  have hp : Legal p 0 := by
    refine ⟨mix_nonneg (by norm_num) (by norm_num) le_rfl, by norm_num [p, mix_sum],
      by simp only [p]; linarith, fun k => le_rfl, ?_⟩
    rw [hm]; intro k; fin_cases k <;> simp [p, hs0]
  have hv : value p = -1 := by
    have h3 : uO 3 0 = -1 := by simp [uO]
    have h5 : uO 5 0 = -1 := by simp [uO]
    simp only [p, value_mix, h3, h5]; norm_num
  refine ⟨p :: cyc s n, Q, Path.cons hp (hm ▸ hQ), ?_, ?_⟩
  · rw [time_cons, (cyc_time s n).1]; simp only [p, hs]; field_simp; ring
  · rw [gain_cons, (cyc_time s n).2, hv]
    have h4 : 4 * s ≤ ε := by
      rw [div_lt_iff₀ hε] at hn
      rw [hs, mul_one_div, div_le_iff₀ hd]; nlinarith
    have : (3*n+2) * s = 1 := by rw [hs]; field_simp
    simp only [p]; nlinarith

/-! ### The same value is approached by three steps from `P` to `λP` -/

theorem sup_three_steps (ε : ℝ) (hε : 0 < ε) :
    ∃ (lam : ℝ) (P : Fin 4 → ℝ) (s₀ s₁ s₂ : Step), 1 ≤ lam ∧
      s₀.j = 0 ∧ s₁.j = 1 ∧ s₂.j = 2 ∧
      Path P [s₀, s₁, s₂] (fun k => lam * P k) ∧
      0 < time [s₀, s₁, s₂] ∧ (1 - ε) * time [s₀, s₁, s₂] ≤ gain [s₀, s₁, s₂] := by
  obtain ⟨r, hr, hr2⟩ : ∃ r : ℝ, 1 < r ∧ r = 1 + ε/4 := ⟨_, by linarith, rfl⟩
  have h1 : (0:ℝ) < 2*r-1 := by linarith
  have h2 : (0:ℝ) < r-1 := by linarith
  have hr0 : (0:ℝ) < r := by linarith
  set x : ℝ := 1/(2*r-1) with hx
  set y : ℝ := (r-1)/(2*r-1) with hy
  set H : ℝ := 1/(r-1) with hH
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hH0 : 0 ≤ H := by positivity
  have hxy : x + y + y = 1 := by rw [hx, hy]; field_simp; ring
  let s₀ : Step := ⟨mix 0 3 4 x y y, 2*r-1, 0⟩
  let s₁ : Step := ⟨mix 1 4 5 x y y, r*(2*r-1), 1⟩
  let s₂ : Step := ⟨mix 2 5 3 x y y, r^2*(2*r-1), 2⟩
  have tx : (2*r-1) * x = 1 := by rw [hx]; field_simp
  have ty : (2*r-1) * y = r-1 := by rw [hy]; field_simp
  have hHr : H * (r-1) = 1 := by rw [hH]; field_simp
  have e1 : move s₀ ![1,0,1,-H] = ![r,r,0,-H-1] := by
    simp only [s₀, move_mix, tx, ty]
    funext k; fin_cases k <;> simp [vel] <;> ring
  have e2 : move s₁ ![r,r,0,-H-1] = ![0,r^2,r^2,-H-1-r] := by
    have a : r * (2*r-1) * x = r := by linear_combination r * tx
    have b : r * (2*r-1) * y = r * (r-1) := by linear_combination r * ty
    simp only [s₁, move_mix, a, b]
    funext k; fin_cases k <;> simp [vel] <;> ring
  have e3 : move s₂ ![0,r^2,r^2,-H-1-r] = fun k => r^3 * ![1,0,1,-H] k := by
    have a : r^2 * (2*r-1) * x = r^2 := by linear_combination r^2 * tx
    have b : r^2 * (2*r-1) * y = r^2 * (r-1) := by linear_combination r^2 * ty
    simp only [s₂, move_mix, a, b]
    funext k; fin_cases k <;> simp [vel]
    all_goals first
      | (ring; done)
      | linear_combination (1 + r + r^2) * hHr
  have hr2' : (0:ℝ) ≤ r^2 := by positivity
  have hr3 : (0:ℝ) ≤ r^3 := by positivity
  have l1 : Legal s₀ ![1,0,1,-H] := by
    refine ⟨mix_nonneg hx0 hy0 hy0, by simpa [s₀, mix_sum] using hxy,
      by simp only [s₀]; linarith, ?_, ?_⟩
    · intro k; fin_cases k <;> simp [s₀] ; linarith
    · rw [e1]; intro k; fin_cases k <;> simp [s₀] <;> linarith
  have l2 : Legal s₁ ![r,r,0,-H-1] := by
    refine ⟨mix_nonneg hx0 hy0 hy0, by simpa [s₁, mix_sum] using hxy,
      mul_nonneg hr0.le h1.le, ?_, ?_⟩
    · intro k; fin_cases k <;> simp [s₁] <;> linarith
    · rw [e2]; intro k; fin_cases k <;> simp [s₁] <;> nlinarith
  have l3 : Legal s₂ ![0,r^2,r^2,-H-1-r] := by
    refine ⟨mix_nonneg hx0 hy0 hy0, by simpa [s₂, mix_sum] using hxy,
      mul_nonneg hr2' h1.le, ?_, ?_⟩
    · intro k; fin_cases k <;> simp [s₂] <;> nlinarith
    · rw [e3]; intro k; fin_cases k <;> simp [s₂, hr3] ; nlinarith
  refine ⟨r^3, ![1,0,1,-H], s₀, s₁, s₂, one_le_pow₀ hr.le, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · refine Path.cons l1 ?_
    rw [e1]; refine Path.cons l2 ?_
    rw [e2]; refine Path.cons l3 ?_
    rw [e3]; exact Path.nil _
  · have : 0 < (2*r-1) * (1 + r + r^2) := mul_pos h1 (by positivity)
    simp [s₀, s₁, s₂]; nlinarith
  · have v0 : value s₀ = x - 2*y := by
      have ha : uO 0 0 = 1 := by simp [uO]
      have hb : uO 3 0 = -1 := by simp [uO]
      have hc : uO 4 0 = -1 := by simp [uO]
      simp only [s₀, value_mix, ha, hb, hc]; ring
    have v1 : value s₁ = x - 2*y := by
      have ha : uO 1 1 = 1 := by simp [uO]
      have hb : uO 4 1 = -1 := by simp [uO]
      have hc : uO 5 1 = -1 := by simp [uO]
      simp only [s₁, value_mix, ha, hb, hc]; ring
    have v2 : value s₂ = x - 2*y := by
      have ha : uO 2 2 = 1 := by simp [uO]
      have hb : uO 5 2 = -1 := by simp [uO]
      have hc : uO 3 2 = -1 := by simp [uO]
      simp only [s₂, value_mix, ha, hb, hc]; ring
    have hv : 1 - ε ≤ x - 2*y := by
      have : x - 2*y = (3-2*r)/(2*r-1) := by rw [hx, hy]; field_simp; ring
      rw [this, le_div_iff₀ h1, hr2]; nlinarith
    have ht : 0 ≤ time [s₀, s₁, s₂] := by
      simp only [time_cons, time_nil, add_zero]
      exact add_nonneg l1.t_nonneg (add_nonneg l2.t_nonneg l3.t_nonneg)
    have : gain [s₀, s₁, s₂] = (x - 2*y) * time [s₀, s₁, s₂] := by
      simp only [gain_cons, gain_nil, time_cons, time_nil, v0, v1, v2]; ring
    rw [this]; exact mul_le_mul_of_nonneg_right hv ht

/-! ### The value 1 is attained by neither form, with any number of steps -/

lemma value_one {s P} (h : Legal s P) (hv : value s = 1) :
    s.j.val < 3 ∧ ∀ k, move s P k = P k + s.t * vel (Fin.castLE (by norm_num : 4 ≤ 11) s.j) k := by
  have hz : ∀ a, s.α a * (1 - uO a s.j) = 0 := by
    have : ∑ a, s.α a * (1 - uO a s.j) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, h.sum_one]
      unfold value at hv; linarith
    intro a
    exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      mul_nonneg (h.nonneg a) (by have := uO_le a s.j; linarith)).1 this a (Finset.mem_univ a)
  have h0 : ∀ a : Fin 11, ¬ (a.val = s.j.val ∧ a.val < 3) → s.α a = 0 := by
    intro a ha
    have := hz a
    rw [uO, if_neg ha] at this; linarith
  set c : Fin 11 := (Fin.castLE (by norm_num : 4 ≤ 11) s.j) with hc
  have hcv : c.val = s.j.val := rfl
  have hne : ∀ a, a ≠ c → s.α a = 0 := by
    intro a ha
    exact h0 a fun h' => ha (Fin.ext (by omega))
  have hsum : ∀ f : Fin 11 → ℝ, ∑ a, s.α a * f a = s.α c * f c := fun f =>
    Finset.sum_eq_single c (fun a _ ha => by rw [hne a ha, zero_mul]) (by simp)
  have h1 : s.α c = 1 := by
    have := hsum fun _ => 1
    simp [h.sum_one] at this; linarith
  constructor
  · by_contra h3
    have := h0 c (by omega)
    rw [h1] at this; exact one_ne_zero this
  · intro k
    simp only [move, hsum fun a => vel a k, h1, one_mul]

def top (y : Fin 4 → ℝ) : ℝ := max (y 0) (max (y 1) (y 2))
def tot (y : Fin 4 → ℝ) : ℝ := y 0 + y 1 + y 2

/-- one full-value step: the invariants, and it cannot start on the diagonal -/
lemma step_inv {s P} (h : Legal s P) (hv : s.t ≠ 0 → value s = 1) :
    top (move s P) = top P ∧ tot (move s P) = tot P ∧ move s P 3 = P 3 - s.t ∧
    (3 * top P = tot P → s.t = 0) := by
  by_cases ht : s.t = 0
  · have : move s P = P := by funext k; simp [move, ht]
    simp [this, ht]
  obtain ⟨hj, hm⟩ := value_one h (hv ht)
  have hpos : 0 < s.t := lt_of_le_of_ne h.t_nonneg (Ne.symm ht)
  have a := h.start
  have b := h.stop
  obtain ⟨α, t, j⟩ := s
  simp only at *
  have a0 := a 0; have a1 := a 1; have a2 := a 2
  have b0 := b 0; have b1 := b 1; have b2 := b 2
  have m0 := hm 0; have m1 := hm 1; have m2 := hm 2; have m3 := hm 3
  have key : ∀ (y : Fin 4 → ℝ) (i : Fin 4), i.val < 3 → y 0 ≤ y i → y 1 ≤ y i → y 2 ≤ y i →
      top y = y i := by
    intro y i hi h0 h1 h2
    have hu : top y ≤ y i := max_le h0 (max_le h1 h2)
    refine le_antisymm hu ?_
    fin_cases i
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
    · simp at hi
  rw [key _ j hj b0 b1 b2, key _ j hj a0 a1 a2]
  unfold tot
  fin_cases j
  all_goals first
    | (exfalso; simp at hj; done)
    | (simp [vel] at m0 m1 m2 m3 a0 a1 a2 b0 b1 b2 ⊢
       refine ⟨by linarith, by linarith, by linarith, fun hd => ?_⟩
       exfalso; linarith)

lemma run_inv {P l Q} (h : Path P l Q) (hg : gain l = time l) :
    top Q = top P ∧ tot Q = tot P ∧ Q 3 = P 3 - time l ∧ (3 * top P = tot P → time l = 0) := by
  induction h with
  | nil => simp
  | @cons P s l Q hs hp ih =>
    have h1 := gain_le_time hp
    have h2 := mul_le_mul_of_nonneg_left (value_le hs) hs.t_nonneg
    simp only [gain_cons, time_cons] at hg
    have hg' : gain l = time l := by linarith
    have hv : s.t ≠ 0 → value s = 1 := by
      intro ht
      have : s.t * value s = s.t * 1 := by linarith
      exact mul_left_cancel₀ ht this
    obtain ⟨i1, i2, i3, i4⟩ := ih hg'
    obtain ⟨j1, j2, j3, j4⟩ := step_inv hs hv
    refine ⟨i1.trans j1, i2.trans j2, by rw [i3, j3, time_cons]; ring, fun hd => ?_⟩
    rw [time_cons, j4 hd, i4 (by rw [j1, j2]; exact hd), add_zero]

/-- Form 1 (any number of steps): from the origin the value 1 is never attained. -/
theorem not_attained_origin {l Q} (h : Path 0 l Q) (hT : 0 < time l) : gain l < time l := by
  refine lt_of_le_of_ne (gain_le_time h) fun hg => ?_
  have := (run_inv h hg).2.2.2 (by simp [top, tot])
  linarith

/-- Form 2 (any number of steps): nor on a path from `P` to `λP`, `λ ≥ 1`, even when the
endpoint is only required to agree with `λP` up to adding a constant to all coordinates. -/
theorem not_attained_scaled {P l Q} (h : Path P l Q) (lam c : ℝ) (hl : 1 ≤ lam)
    (hQ : ∀ k, Q k = lam * P k + c) (hT : 0 < time l) : gain l < time l := by
  refine lt_of_le_of_ne (gain_le_time h) fun hg => ?_
  obtain ⟨h1, h2, h3, h4⟩ := run_inv h hg
  have htop : top Q = lam * top P + c := by
    have h0 : 0 ≤ lam := by linarith
    simp only [top, hQ, mul_max_of_nonneg _ _ h0, max_add_add_right]
  have htot : tot Q = lam * tot P + 3*c := by simp only [tot, hQ]; ring
  have key : (lam - 1) * (3 * top P - tot P) = 0 := by
    rw [htop] at h1; rw [htot] at h2; linear_combination 3 * h1 - h2
  rcases mul_eq_zero.1 key with hz | hz
  · have : lam = 1 := by linarith
    subst this
    have hc : c = 0 := by rw [htot] at h2; linarith
    rw [hQ, hc] at h3; linarith
  · have := h4 (by linarith)
    linarith

end Conj11

#print axioms Conj11.payoffs_bounded
#print axioms Conj11.no_weakly_dominated
#print axioms Conj11.columns_span
#print axioms Conj11.gain_le_time
#print axioms Conj11.sup_from_origin
#print axioms Conj11.sup_three_steps
#print axioms Conj11.not_attained_origin
#print axioms Conj11.not_attained_scaled

/-
Conjecture 11 of Deng, Schneider, Sivan (arXiv:1909.13861v2), supremum form, for N = 3 learner
actions: if no path of at most 3 steps in distinct regions, from the origin or from P to λP (λ ≥ 1),
has average utility above c, then no policy from the origin has.
States are cumulative learner utilities u ∈ ℝ³, compared up to adding a constant.
-/

namespace Conj11Three

abbrev V3 := Fin 3 → ℝ

def cst (c : ℝ) : V3 := fun _ => c
/-- generator of the boundary ray on which coordinate `k` is below the two others -/
def ρ (k : Fin 3) : V3 := Pi.single k (-1)
def InRegion (j : Fin 3) (u : V3) : Prop := ∀ i, u i ≤ u j

/-- `K j d z`: in region `j` one can move by `d` (up to constants) with excess reward `z`. -/
structure Cones (K : Fin 3 → V3 → ℝ → Prop) : Prop where
  add : ∀ {j d z d' z'}, K j d z → K j d' z' → K j (d + d') (z + z')
  smul : ∀ {j d z} {a : ℝ}, 0 ≤ a → K j d z → K j (a • d) (a * z)
  shift : ∀ {j d z} (c : ℝ), K j d z → K j (d + cst c) z
  total : ∀ j d, ∃ z, K j d z

structure Step where
  j : Fin 3
  d : V3
  z : ℝ

inductive Path (K : Fin 3 → V3 → ℝ → Prop) : V3 → List Step → V3 → Prop
  | nil (P) : Path K P [] P
  | cons {P l Q} {s : Step} : K s.j s.d s.z → InRegion s.j P → InRegion s.j (P + s.d) →
      Path K (P + s.d) l Q → Path K P (s :: l) Q

def excess (l : List Step) : ℝ := (l.map (·.z)).sum
@[simp] lemma excess_nil : excess [] = 0 := rfl
@[simp] lemma excess_cons (s l) : excess (s :: l) = s.z + excess l := by simp [excess]

/-- the two forms of the conjecture have no positive excess -/
def ShortOK (K : Fin 3 → V3 → ℝ → Prop) : Prop :=
  ∀ l P Q, Path K P l Q → l.length ≤ 3 → (l.map (·.j)).Nodup →
    ((∃ c, P = cst c) ∨ ∃ lam c : ℝ, 1 ≤ lam ∧ Q = lam • P + cst c) → excess l ≤ 0

variable {K : Fin 3 → V3 → ℝ → Prop}

lemma region_two {j k l : Fin 3} (hk : k ≠ j) (hl : l ≠ j) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    InRegion j (s • ρ k + t • ρ l) := by
  intro i
  simp only [ρ, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    if_neg hk.symm, if_neg hl.symm]
  split_ifs <;> linarith

lemma region_ray {j k : Fin 3} (hk : k ≠ j) {s : ℝ} (hs : 0 ≤ s) : InRegion j (s • ρ k) := by
  have := region_two hk hk hs (le_refl (0:ℝ))
  simpa using this

lemma region_shift {j u} (c : ℝ) : InRegion j (u + cst c) ↔ InRegion j u := by
  simp [InRegion, cst]

lemma region_zero (j : Fin 3) : InRegion j 0 := fun _ => le_rfl

lemma one_step (h : ShortOK K) {j d z} (hK : K j d z) (hd : InRegion j d) : z ≤ 0 := by
  have p : Path K 0 [⟨j, d, z⟩] (0 + d) :=
    Path.cons hK (region_zero j) (by simpa using hd) (Path.nil _)
  simpa using h _ _ _ p (by simp) (by simp) (Or.inl ⟨0, rfl⟩)

lemma zero_move (h : ShortOK K) {j z} (hK : K j 0 z) : z ≤ 0 := one_step h hK (region_zero j)

/-- forward along a ray in one region and back in another -/
lemma to_and_fro (hC : Cones K) (h : ShortOK K) {j j' k : Fin 3} (hj : k ≠ j) (hj' : k ≠ j')
    {y z} (h1 : K j (ρ k) y) (h2 : K j' (-ρ k) z) : y + z ≤ 0 := by
  by_cases e : j = j'
  · subst e
    have := hC.add h1 h2
    rw [add_neg_cancel] at this
    exact zero_move h this
  · have r : ∀ (i : Fin 3), k ≠ i → InRegion i (ρ k) := fun i hi => by
      simpa using region_ray hi (zero_le_one)
    have r2 : ∀ (i : Fin 3), k ≠ i → InRegion i (ρ k + ρ k) := fun i hi => by
      simpa using region_two hi hi zero_le_one zero_le_one
    have back : ρ k + ρ k + -ρ k = ρ k := by abel
    have p : Path K (ρ k) [⟨j, ρ k, y⟩, ⟨j', -ρ k, z⟩] (ρ k + ρ k + -ρ k) :=
      Path.cons h1 (r j hj) (r2 j hj)
        (Path.cons h2 (r2 j' hj') (by rw [back]; exact r j' hj') (Path.nil _))
    have := h _ _ _ p (by simp) (by simp [e]) (Or.inr ⟨1, 0, le_rfl, by
      rw [back]; funext i; simp [cst]⟩)
    simpa using this

/-! ### Cyclic walks -/

lemma fin3 {δ : Fin 3} (hδ : δ ≠ 0) : δ = 1 ∨ δ = 2 := by
  revert hδ; revert δ; decide

lemma facts : ∀ δ k : Fin 3, δ ≠ 0 → k + δ ≠ k ∧ k + δ + δ ≠ k ∧ k + δ + δ + δ = k ∧
    k ≠ k + 2*δ ∧ k + δ ≠ k + 2*δ := by decide

/-- A three step cycle from node `k` that returns to the same ray, `b` further out. -/
lemma cycle_bound (h : ShortOK K) {δ k : Fin 3} (hδ : δ ≠ 0) (n : Fin 3 → ℝ) (hn : ∀ m, 0 ≤ n m)
    {b : ℝ} (hb : 0 ≤ b) (D : Fin 3 → V3) (Z : Fin 3 → ℝ)
    (hK : ∀ m, K (m + 2*δ) (D m) (Z m))
    (hD : ∀ m, D m = (n (m+δ) + if m + δ = k then b else 0) • ρ (m+δ) - n m • ρ m) :
    ∑ m, Z m ≤ 0 := by
  have e1 := (facts δ k hδ).1
  have e2 := (facts δ k hδ).2.1
  have e3 := (facts δ k hδ).2.2.1
  have r1 : ∀ m : Fin 3, m ≠ m + 2*δ := fun m => (facts δ m hδ).2.2.2.1
  have r2 : ∀ m : Fin 3, m + δ ≠ m + 2*δ := fun m => (facts δ m hδ).2.2.2.2
  have p1 : n k • ρ k + D k = n (k+δ) • ρ (k+δ) := by rw [hD, if_neg e1, add_zero]; abel
  have p2 : n (k+δ) • ρ (k+δ) + D (k+δ) = n (k+δ+δ) • ρ (k+δ+δ) := by
    rw [hD, if_neg e2, add_zero]; abel
  have p3 : n (k+δ+δ) • ρ (k+δ+δ) + D (k+δ+δ) = (n k + b) • ρ k := by
    rw [hD, if_pos e3, e3]; abel
  have path : Path K (n k • ρ k)
      [⟨k + 2*δ, D k, Z k⟩, ⟨k+δ + 2*δ, D (k+δ), Z (k+δ)⟩,
        ⟨k+δ+δ + 2*δ, D (k+δ+δ), Z (k+δ+δ)⟩] ((n k + b) • ρ k) := by
    refine Path.cons (hK k) (region_ray (r1 k) (hn k)) ?_ ?_
    · show InRegion _ (n k • ρ k + D k)
      rw [p1]; exact region_ray (r2 k) (hn _)
    show Path K (n k • ρ k + D k) _ _
    rw [p1]
    refine Path.cons (hK _) (region_ray (r1 _) (hn _)) ?_ ?_
    · show InRegion _ (n (k+δ) • ρ (k+δ) + D (k+δ))
      rw [p2]; exact region_ray (r2 _) (hn _)
    show Path K (n (k+δ) • ρ (k+δ) + D (k+δ)) _ _
    rw [p2]
    refine Path.cons (hK _) (region_ray (r1 _) (hn _)) ?_ ?_
    · show InRegion _ (n (k+δ+δ) • ρ (k+δ+δ) + D (k+δ+δ))
      rw [p3]
      have := r2 (k+δ+δ); rw [e3] at this
      exact region_ray this (add_nonneg (hn k) hb)
    show Path K (n (k+δ+δ) • ρ (k+δ+δ) + D (k+δ+δ)) _ _
    rw [p3]; exact Path.nil _
  have nodup : [k + 2*δ, k+δ + 2*δ, k+δ+δ + 2*δ].Nodup := by
    have : ∀ δ k : Fin 3, δ ≠ 0 → [k + 2*δ, k+δ + 2*δ, k+δ+δ + 2*δ].Nodup := by decide
    exact this δ k hδ
  have form : (∃ c, n k • ρ k = cst c) ∨
      ∃ lam c : ℝ, 1 ≤ lam ∧ (n k + b) • ρ k = lam • (n k • ρ k) + cst c := by
    rcases (hn k).eq_or_lt with h0 | h0
    · left; exact ⟨0, by rw [← h0, zero_smul]; rfl⟩
    · right
      refine ⟨(n k + b)/n k, 0, (one_le_div h0).2 (by linarith), ?_⟩
      have : cst 0 = 0 := rfl
      rw [this, add_zero, smul_smul, div_mul_cancel₀ _ h0.ne']
  have := h _ _ _ path (by simp) (by simpa using nodup) form
  simp only [excess_cons, excess_nil, add_zero] at this
  have sum : ∑ m, Z m = Z k + (Z (k+δ) + Z (k+δ+δ)) := by
    rw [Fin.sum_univ_three]
    rcases fin3 hδ with rfl | rfl <;> fin_cases k <;> simp <;> ring
  linarith

/-- `x` is the value of a walk that goes round in direction `δ`, from the origin to one unit on ray
`k`: a source of `a` units on ray `i`, and the steps merged edge by edge. -/
def Walk (K : Fin 3 → V3 → ℝ → Prop) (δ k : Fin 3) (x : ℝ) : Prop :=
  ∃ (i ji : Fin 3) (a y : ℝ) (S T Z : Fin 3 → ℝ),
    i ≠ ji ∧ K ji (ρ i) y ∧ 0 ≤ a ∧ (∀ m, 0 ≤ S m) ∧ (∀ m, 0 ≤ T m) ∧
    (∀ m, K (m + 2*δ) (T m • ρ (m+δ) - S m • ρ m) (Z m)) ∧
    (∀ m, (if m = i then a else 0) + T (m - δ) = S m + if m = k then 1 else 0) ∧
    x = a * y + ∑ m, Z m

lemma walk_base (hC : Cones K) (δ : Fin 3) {k j : Fin 3} (hk : k ≠ j) {y} (hy : K j (ρ k) y) :
    Walk K δ k y := by
  have zero : ∀ m : Fin 3, K (m + 2*δ) 0 0 := fun m => by
    obtain ⟨z, hz⟩ := hC.total (m + 2*δ) 0
    simpa using hC.smul (a := 0) le_rfl hz
  refine ⟨k, j, 1, y, 0, 0, 0, hk, hy, zero_le_one, fun _ => le_rfl, fun _ => le_rfl,
    fun m => by simpa using zero m, fun m => by simp, by simp⟩

lemma walk_step (hC : Cones K) {δ k : Fin 3} {x s z : ℝ} (hx : Walk K δ k x) (hs : 0 ≤ s)
    (hz : K (k + 2*δ) (ρ (k+δ) - s • ρ k) z) : Walk K δ (k+δ) (z + s * x) := by
  obtain ⟨i, ji, a, y, S, T, Z, hi, hy, ha, hS, hT, hK, hcons, hx⟩ := hx
  refine ⟨i, ji, s*a, y, fun m => s * S m + if m = k then s else 0,
    fun m => s * T m + if m = k then 1 else 0,
    fun m => s * Z m + if m = k then z else 0,
    hi, hy, mul_nonneg hs ha, ?_, ?_, ?_, ?_, ?_⟩
  · intro m; have := mul_nonneg hs (hS m); dsimp only; split <;> linarith
  · intro m; have := mul_nonneg hs (hT m); dsimp only; split <;> linarith
  · intro m
    by_cases e : m = k
    · subst e
      have := hC.add (hC.smul hs (hK m)) hz
      simp only [if_true]
      convert this using 1
      module
    · simpa only [if_neg e, add_zero, smul_sub, smul_smul] using hC.smul hs (hK m)
  · intro m
    have c := congrArg (s * ·) (hcons m)
    have e : (m - δ = k) = (m = k + δ) := propext sub_eq_iff_eq_add
    simp only [mul_add, mul_ite, mul_one, mul_zero] at c
    simp only [e, ite_mul, zero_mul]
    have : (if m = i then s * a else 0) = if m = i then s * a else 0 := rfl
    linarith
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, hx]
    ring

/-- Merge the source (and possibly a sink) into the edge of its region: the result is a cycle. -/
lemma walk_bound (hC : Cones K) (h : ShortOK K) {δ k : Fin 3} (hδ : δ ≠ 0) {x : ℝ}
    (hx : Walk K δ k x) : x ≤ 0 ∧ ∀ j w, k ≠ j → K j (-ρ k) w → x + w ≤ 0 := by
  obtain ⟨i, ji, a, y, S, T, Z, hi, hy, ha, hS, hT, hK, hcons, rfl⟩ := hx
  have hy0 : y ≤ 0 := one_step h hy (by simpa using region_ray hi zero_le_one)
  -- the general estimate: source `a'`, sink `b` of value `w`, sink `b'` left open
  have key : ∀ (a' b b' w : ℝ) (jk : Fin 3), 0 ≤ a' → 0 ≤ b → 0 ≤ b' →
      k ≠ jk → K jk (-ρ k) w → (i = k → a' = 0 ∨ (b = 0 ∧ b' = 0)) →
      (∀ m, (if m = i then a' else 0) + T (m - δ) = S m + (if m = k then b else 0)
        + (if m = k then b' else 0)) →
      a' * y + b * w + ∑ m, Z m ≤ 0 := by
    intro a' b b' w jk ha' hb hb' hjk hw hboth hc
    let mi := ji + δ
    let mk := jk + δ
    have hmi : mi + 2*δ = ji := by
      show ji + δ + 2*δ = ji
      rcases fin3 hδ with rfl | rfl <;> clear hy hi <;> revert ji <;> decide
    have hmk : mk + 2*δ = jk := by
      show jk + δ + 2*δ = jk
      rcases fin3 hδ with rfl | rfl <;> clear hw hjk <;> revert jk <;> decide
    have adj : ∀ u ju : Fin 3, u ≠ ju → ju + δ = u ∨ ju + δ + δ = u := by
      rcases fin3 hδ with rfl | rfl <;> decide
    let D : Fin 3 → V3 := fun m => (T m • ρ (m+δ) - S m • ρ m)
      + (if m = mi then a' else 0) • ρ i + (if m = mk then b else 0) • (-ρ k)
    let Z' : Fin 3 → ℝ := fun m => Z m + (if m = mi then a' else 0) * y
      + (if m = mk then b else 0) * w
    have hD' : ∀ m, K (m + 2*δ) (D m) (Z' m) := by
      intro m
      have z0 : K (m + 2*δ) 0 0 := by
        obtain ⟨z, hz⟩ := hC.total (m + 2*δ) 0
        simpa using hC.smul (a := 0) le_rfl hz
      have s1 : K (m + 2*δ) ((if m = mi then a' else 0) • ρ i)
          ((if m = mi then a' else 0) * y) := by
        split
        · rename_i e; subst e; rw [hmi]; exact hC.smul ha' hy
        · simpa using z0
      have s2 : K (m + 2*δ) ((if m = mk then b else 0) • (-ρ k))
          ((if m = mk then b else 0) * w) := by
        split
        · rename_i e; subst e; rw [hmk]; exact hC.smul hb hw
        · simpa using z0
      exact hC.add (hC.add (hK m) s1) s2
    -- amount passing through each node
    let n : Fin 3 → ℝ := fun m => S m - (if m = i ∧ mi = m then a' else 0)
      + (if m = k ∧ mk = m then b else 0)
    have hn2 : ∀ m, n m = T (m - δ) + (if m = i ∧ mi = m - δ then a' else 0)
        - (if m = k ∧ mk = m - δ then b else 0) - (if m = k then b' else 0) := by
      intro m
      have c := hc m
      have split : ∀ (u ju : Fin 3) (v : ℝ), u ≠ ju → (if m = u then v else 0) =
          (if m = u ∧ ju + δ = m then v else 0) + (if m = u ∧ ju + δ = m - δ then v else 0) := by
        intro u ju v hu
        by_cases e : m = u
        · subst e
          have nm : ¬ m = m - δ := fun r => hδ (sub_eq_self.1 r.symm)
          have excl : ∀ q : Fin 3, ¬ (q = m ∧ q = m - δ) := by
            rcases fin3 hδ with rfl | rfl <;> clear c hu <;> revert m <;> decide
          rcases adj m ju hu with q | q
          · have q' : ¬ ju + δ = m - δ := fun r => excl _ ⟨q, r⟩
            simp [q, nm]
          · have r : ju + δ = m - δ := eq_sub_of_add_eq q
            have q' : ¬ ju + δ = m := fun t => excl _ ⟨t, r⟩
            have q'' : ¬ m - δ = m := fun t => q' (r.trans t)
            simp [r, q'']
        · simp [e]
      have A := split i ji a' hi
      have B := split k jk b hjk
      show S m - _ + _ = _
      simp only [mi, mk]
      linarith
    have hn0 : ∀ m, 0 ≤ n m := by
      intro m
      have c := hc m
      have hSm := hS m
      have hTm := hT (m - δ)
      by_cases e : m = i ∧ mi = m
      · obtain ⟨e1, e2⟩ := e
        by_cases ek : m = k
        · rcases hboth (e1.symm.trans ek) with z | ⟨z1, z2⟩
          · show 0 ≤ S m - _ + _
            simp only [z, ite_self, sub_zero]; split <;> linarith
          · show 0 ≤ S m - _ + _
            rw [if_pos ⟨e1, e2⟩]
            simp only [z1, z2, ite_self, add_zero, if_pos e1] at c ⊢
            linarith
        · show 0 ≤ S m - _ + _
          rw [if_pos ⟨e1, e2⟩]
          simp only [if_pos e1, if_neg ek, add_zero] at c
          rw [if_neg (fun h => ek h.1)]; linarith
      · show 0 ≤ S m - _ + _
        rw [if_neg e]; split <;> linarith
    have hDn : ∀ m, D m = (n (m+δ) + if m + δ = k then b' else 0) • ρ (m+δ) - n m • ρ m := by
      intro m
      have e1 : m + δ - δ = m := add_sub_cancel_right m δ
      have A : n (m+δ) + (if m + δ = k then b' else 0) = T m
          + (if m + δ = i ∧ mi = m then a' else 0) - (if m + δ = k ∧ mk = m then b else 0) := by
        rw [hn2 (m+δ), e1]; ring
      have B : n m = S m - (if m = i ∧ mi = m then a' else 0)
          + (if m = k ∧ mk = m then b else 0) := rfl
      have ne : ∀ q : Fin 3, ¬ (q + δ = q) := by
        rcases fin3 hδ with rfl | rfl <;> decide
      have merge : ∀ (u ju : Fin 3) (v : ℝ), u ≠ ju → (if m = ju + δ then v else 0) • ρ u =
          (if m + δ = u ∧ ju + δ = m then v else 0) • ρ (m+δ)
          + (if m = u ∧ ju + δ = m then v else 0) • ρ m := by
        intro u ju v hu
        by_cases e : m = ju + δ
        · rcases adj u ju hu with q | q
          · have : m = u := e.trans q
            subst this
            simp [← e, ne m, hδ]
          · have : m + δ = u := by rw [e]; exact q
            subst this
            simp [← e, hδ, show ¬ m = m + δ from fun h => ne m h.symm]
        · simp [e, Ne.symm e]
      have M1 := merge i ji a' hi
      have M2 := merge k jk b hjk
      rw [A, B]
      show (T m • ρ (m+δ) - S m • ρ m) + (if m = mi then a' else 0) • ρ i
        + (if m = mk then b else 0) • (-ρ k) = _
      simp only [mi, mk] at M1 M2 ⊢
      rw [smul_neg, M1, M2]
      module
    have := cycle_bound h hδ n hn0 (k := k) hb' D Z' hD' hDn
    simp only [Z', Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at this
    linarith
  obtain ⟨w0, hw0⟩ := hC.total ji (-ρ k)
  constructor
  · -- ending on ray k with nothing to pay
    obtain ⟨jk, hjk⟩ : ∃ jk : Fin 3, k ≠ jk := ⟨k+1, (by decide : ∀ q : Fin 3, q ≠ q+1) k⟩
    obtain ⟨w, hw⟩ := hC.total jk (-ρ k)
    by_cases e : i = k
    · subst e
      rcases le_total 1 a with h1 | h1
      · have := key (a-1) 0 0 w jk (by linarith) le_rfl le_rfl hjk hw (fun _ => Or.inr ⟨rfl, rfl⟩)
          (fun m => by
            have := hcons m
            by_cases em : m = i <;> simp [em] at this ⊢ <;> linarith)
        nlinarith
      · have := key 0 0 (1-a) w jk le_rfl le_rfl (by linarith) hjk hw (fun _ => Or.inl rfl)
          (fun m => by
            have := hcons m
            by_cases em : m = i <;> simp [em] at this ⊢ <;> linarith)
        nlinarith
    · exact (by
        have := key a 0 1 w jk ha le_rfl zero_le_one hjk hw (fun h => absurd h e)
          (fun m => by simpa using hcons m)
        linarith)
  · intro j w hj hw
    by_cases e : i = k
    · subst e
      have tf := to_and_fro hC h hi hj hy hw
      rcases le_total 1 a with h1 | h1
      · have := key (a-1) 0 0 w j (by linarith) le_rfl le_rfl hj hw (fun _ => Or.inr ⟨rfl, rfl⟩)
          (fun m => by
            have := hcons m
            by_cases em : m = i <;> simp [em] at this ⊢ <;> linarith)
        nlinarith
      · have := key 0 (1-a) 0 w j le_rfl (by linarith) le_rfl hj hw (fun _ => Or.inl rfl)
          (fun m => by
            have := hcons m
            by_cases em : m = i <;> simp [em] at this ⊢ <;> linarith)
        nlinarith
    · have := key a 1 0 w j ha zero_le_one le_rfl hj hw (fun h => absurd h e)
        (fun m => by simpa using hcons m)
      linarith

/-! ### All walks, and the potential -/

inductive Reach (K : Fin 3 → V3 → ℝ → Prop) : Fin 3 → ℝ → Prop
  | base {k j y} : k ≠ j → K j (ρ k) y → Reach K k y
  | step {k δ x s z} : δ ≠ 0 → Reach K k x → 0 ≤ s → K (k + 2*δ) (ρ (k+δ) - s • ρ k) z →
      Reach K (k+δ) (z + s * x)

/-- a walk that never turns back: every step goes round in direction `δ` -/
inductive Red (K : Fin 3 → V3 → ℝ → Prop) (δ : Fin 3) : Fin 3 → ℝ → Prop
  | base {k j y} : k ≠ j → K j (ρ k) y → Red K δ k y
  | step {k x s z} : Red K δ k x → 0 ≤ s → K (k + 2*δ) (ρ (k+δ) - s • ρ k) z →
      Red K δ (k+δ) (z + s * x)

lemma red_walk (hC : Cones K) {δ k x} (h : Red K δ k x) : Walk K δ k x := by
  induction h with
  | base hk hy => exact walk_base hC δ hk hy
  | step _ hs hz ih => exact walk_step hC ih hs hz

lemma red_inv {δ k x} (h : Red K δ k x) : (∃ j, k ≠ j ∧ K j (ρ k) x) ∨
    ∃ k0 x0 s0 z0, k0 + δ = k ∧ Red K δ k0 x0 ∧ 0 ≤ s0 ∧ K (k0 + 2*δ) (ρ k - s0 • ρ k0) z0 ∧
      x = z0 + s0 * x0 := by
  cases h with
  | base hk hy => exact Or.inl ⟨_, hk, hy⟩
  | step hw hs hz => exact Or.inr ⟨_, _, _, _, rfl, hw, hs, hz, rfl⟩

/-- backtracking never helps -/
lemma reach_le_red (hC : Cones K) (h : ShortOK K) {k x} (hr : Reach K k x) :
    ∃ x', x ≤ x' ∧ ∃ δ, δ ≠ 0 ∧ Red K δ k x' := by
  induction hr with
  | base hk hy => exact ⟨_, le_rfl, 1, by decide, Red.base hk hy⟩
  | @step k δ x s z hδ _ hs hz ih =>
    obtain ⟨x', hxx, δ', hδ', hw⟩ := ih
    refine (?_ : ∃ x'', z + s * x' ≤ x'' ∧ ∃ d, d ≠ 0 ∧ Red K d (k+δ) x'').imp
      fun x'' p => ⟨le_trans (by nlinarith) p.1, p.2⟩
    by_cases e : δ' = δ
    · subst e
      exact ⟨_, le_rfl, δ', hδ', Red.step hw hs hz⟩
    have F : ∀ δ d k : Fin 3, δ ≠ 0 → d ≠ 0 → d ≠ δ →
        k = (k + δ) + d ∧ (k+δ) + 2*d = k + 2*δ := by decide
    have opp := F δ δ' k hδ hδ' e
    have reg : k + δ ≠ k + 2*δ := (facts δ k hδ).2.2.2.2
    rcases red_inv hw with ⟨j, hk, hy⟩ | ⟨k0, x0, s0, z0, hk, hw0, hs0, hz0, rfl⟩
    · exact ⟨_, le_rfl, δ, hδ, Red.step (Red.base hk hy) hs hz⟩
    · have hk0 : k0 = k + δ := add_right_cancel (hk.trans opp.1)
      subst hk0
      rw [opp.2] at hz0
      have sum := hC.add hz (hC.smul hs hz0)
      have eq : ρ (k+δ) - s • ρ k + s • (ρ k - s0 • ρ (k+δ)) = (1 - s*s0) • ρ (k+δ) := by
        module
      rw [eq] at sum
      rcases lt_trichotomy (s*s0) 1 with c | c | c
      · have u : 0 < 1 - s*s0 := by linarith
        have q := hC.smul (inv_nonneg.2 u.le) sum
        rw [smul_smul, inv_mul_cancel₀ u.ne', one_smul] at q
        set y := (1 - s*s0)⁻¹ * (z + s*z0) with hy
        have val : z + s * (z0 + s0 * x0) = (1 - s*s0) * y + (s*s0) * x0 := by
          rw [hy, ← mul_assoc, mul_inv_cancel₀ u.ne']; ring
        have ss : 0 ≤ s*s0 := mul_nonneg hs hs0
        rcases le_total x0 y with m | m
        · exact ⟨y, by rw [val]; nlinarith, δ, hδ, Red.base reg q⟩
        · exact ⟨x0, by rw [val]; nlinarith, δ', hδ', hw0⟩
      · rw [c, sub_self, zero_smul] at sum
        have := zero_move h sum
        exact ⟨x0, by have e1 : s * (s0 * x0) = x0 := by rw [← mul_assoc, c, one_mul]
                      nlinarith, δ', hδ', hw0⟩
      · have u : 0 < s*s0 - 1 := by linarith
        have q := hC.smul (inv_nonneg.2 u.le) sum
        have : (s*s0 - 1)⁻¹ • (1 - s*s0) • ρ (k+δ) = -ρ (k+δ) := by
          rw [smul_smul, show (1 - s*s0) = -(s*s0 - 1) by ring, mul_neg, inv_mul_cancel₀ u.ne',
            neg_one_smul]
        rw [this] at q
        have b := (walk_bound hC h hδ' (red_walk hC hw0)).2 _ _ reg q
        set y := (s*s0 - 1)⁻¹ * (z + s*z0) with hy
        have val : z + s * (z0 + s0 * x0) = x0 + (s*s0 - 1) * (x0 + y) := by
          have t : (s*s0 - 1) * y = z + s*z0 := by
            rw [hy, ← mul_assoc, mul_inv_cancel₀ u.ne', one_mul]
          linear_combination (-1 : ℝ) * t
        exact ⟨x0, by rw [val]; nlinarith, δ', hδ', hw0⟩

lemma reach_bound (hC : Cones K) (h : ShortOK K) {k x} (hr : Reach K k x) :
    x ≤ 0 ∧ ∀ j w, k ≠ j → K j (-ρ k) w → x + w ≤ 0 := by
  obtain ⟨x', hx, δ, hδ, hw⟩ := reach_le_red hC h hr
  obtain ⟨b1, b2⟩ := walk_bound hC h hδ (red_walk hC hw)
  exact ⟨hx.trans b1, fun j w hj hK => by have := b2 j w hj hK; linarith⟩

/-- the potential on the three rays -/
lemma potential (hC : Cones K) (h : ShortOK K) : ∃ v : Fin 3 → ℝ,
    (∀ k, v k ≤ 0) ∧
    (∀ k j z, k ≠ j → K j (ρ k) z → z ≤ v k) ∧
    (∀ k j z, k ≠ j → K j (-ρ k) z → z ≤ -v k) ∧
    (∀ k δ : Fin 3, δ ≠ 0 → ∀ s t z : ℝ, 0 ≤ s → 0 ≤ t →
      K (k + 2*δ) (t • ρ (k+δ) - s • ρ k) z → z ≤ t * v (k+δ) - s * v k) := by
  have adj : ∀ k : Fin 3, k ≠ k+1 := by decide
  have ne : ∀ k, {x | Reach K k x}.Nonempty := fun k => by
    obtain ⟨y, hy⟩ := hC.total (k+1) (ρ k)
    exact ⟨y, Reach.base (adj k) hy⟩
  have bdd : ∀ k, BddAbove {x | Reach K k x} := fun k =>
    ⟨0, fun _ hx => (reach_bound hC h hx).1⟩
  let v := fun k => sSup {x | Reach K k x}
  have le_v : ∀ {k x}, Reach K k x → x ≤ v k := fun hx => le_csSup (bdd _) hx
  have h1 : ∀ k j z, k ≠ j → K j (ρ k) z → z ≤ v k := fun _ _ _ hk hz =>
    le_v (Reach.base hk hz)
  have h2 : ∀ k j z, k ≠ j → K j (-ρ k) z → z ≤ -v k := fun k j z hk hz => by
    have : v k ≤ -z := csSup_le (ne k) fun x hx => by
      have := (reach_bound hC h hx).2 j z hk hz
      linarith
    linarith
  refine ⟨v, fun k => csSup_le (ne k) fun _ hx => (reach_bound hC h hx).1, h1, h2, ?_⟩
  intro k δ hδ s t z hs ht hz
  have reg : k ≠ k + 2*δ := (facts δ k hδ).2.2.2.1
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_smul, zero_sub] at hz
    rcases hs.eq_or_lt with rfl | hs
    · rw [zero_smul, neg_zero] at hz
      have := zero_move h hz
      simpa using this
    · have q := hC.smul (inv_nonneg.2 hs.le) hz
      rw [smul_neg, smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at q
      have := mul_le_mul_of_nonneg_left (h2 k _ _ reg q) hs.le
      rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at this
      linarith
  · have q := hC.smul (inv_nonneg.2 ht.le) hz
    rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at q
    set s' := t⁻¹ * s with hs'
    have s0 : 0 ≤ s' := mul_nonneg (inv_nonneg.2 ht.le) hs
    have main : t⁻¹ * z + s' * v k ≤ v (k+δ) := by
      rcases s0.eq_or_lt with e | e
      · rw [← e] at q ⊢
        have := le_v (Reach.step hδ (ne k).some_mem le_rfl q)
        simpa using this
      · have : v k ≤ (v (k+δ) - t⁻¹ * z) / s' := csSup_le (ne k) fun x hx => by
          rw [le_div_iff₀ e]
          have := le_v (Reach.step hδ hx s0 q)
          linarith
        rw [le_div_iff₀ e] at this
        linarith
    have := mul_le_mul_of_nonneg_left main ht.le
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul, hs', ← mul_assoc,
      ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at this
    linarith

/-! ### From the potential to all paths -/

/-- consecutive steps in one region can be merged -/
lemma merge (hC : Cones K) {P l Q} (h : Path K P l Q) :
    ∃ l', Path K P l' Q ∧ excess l' = excess l ∧ l'.IsChain (fun a b => a.j ≠ b.j) := by
  induction h with
  | nil P => exact ⟨[], Path.nil _, rfl, List.IsChain.nil⟩
  | @cons P l Q s hK hP hQ _ ih =>
    obtain ⟨l', p, e, c⟩ := ih
    cases p with
    | nil => exact ⟨[s], Path.cons hK hP hQ (Path.nil _), by simp [← e], List.IsChain.singleton _⟩
    | @cons _ l'' _ t hK' _ hQ' p' =>
      by_cases ej : s.j = t.j
      · have assoc : P + (s.d + t.d) = P + s.d + t.d := by abel
        refine ⟨⟨s.j, s.d + t.d, s.z + t.z⟩ :: l'', Path.cons (hC.add hK (ej ▸ hK')) hP ?_ ?_,
          by simp [← e, add_assoc], ?_⟩
        · show InRegion s.j (P + (s.d + t.d))
          rw [assoc, ej]; exact hQ'
        · show Path K (P + (s.d + t.d)) _ _
          rw [assoc]; exact p'
        · cases l'' with
          | nil => exact List.IsChain.singleton _
          | cons u m =>
            rw [List.isChain_cons_cons] at c ⊢
            exact ⟨fun h => c.1 (ej ▸ h), c.2⟩
      · exact ⟨s :: t :: l'', Path.cons hK hP hQ (Path.cons hK' ‹_› hQ' p'), by simp [← e],
          List.isChain_cons_cons.2 ⟨ej, c⟩⟩

/-- `u` is at position `s` on ray `k`, up to constants -/
def OnRay (u : V3) (k : Fin 3) (s c : ℝ) : Prop := u = s • ρ k + cst c

lemma third : ∀ a b : Fin 3, a ≠ b → ∃ l, l ≠ a ∧ l ≠ b := by decide
lemma cases3 : ∀ j k : Fin 3, k ≠ j → ∃ δ, δ ≠ 0 ∧ j = k + 2*δ := by decide
lemma others : ∀ j k : Fin 3, k ≠ j → ∃ l, l ≠ j ∧ l ≠ k ∧ ∀ i, i = j ∨ i = k ∨ i = l := by decide

lemma junction {u : V3} {j j' : Fin 3} (h : j ≠ j') (a : InRegion j u) (b : InRegion j' u) :
    ∃ l s c, l ≠ j ∧ l ≠ j' ∧ 0 ≤ s ∧ OnRay u l s c := by
  obtain ⟨l, h1, h2⟩ := third j j' h
  refine ⟨l, u j - u l, u j, h1, h2, sub_nonneg.2 (a l), ?_⟩
  have e : u j' = u j := le_antisymm (a j') (b j)
  have all : ∀ i : Fin 3, i = j ∨ i = j' ∨ i = l := by
    revert h h1 h2; clear a b e; revert j j' l; decide
  funext i
  rcases all i with rfl | rfl | rfl
  · simp [ρ, cst, Pi.single_apply, h1.symm]
  · simp [ρ, cst, Pi.single_apply, h2.symm, e]
  · simp [ρ, cst]

theorem all_paths (hC : Cones K) (h : ShortOK K) {l Q} (p : Path K 0 l Q) : excess l ≤ 0 := by
  obtain ⟨v, v0, f, b, e⟩ := potential hC h
  have main : ∀ (l : List Step) (P Q : V3), Path K P l Q → l.IsChain (fun a b => a.j ≠ b.j) →
      ∀ k s c, 0 ≤ s → OnRay P k s c → (∀ t ∈ l.head?, s = 0 ∨ k ≠ t.j) →
      excess l ≤ -(s * v k) := by
    intro l
    induction l with
    | nil => intro P Q _ _ k s c hs _ _; have := mul_nonpos_of_nonneg_of_nonpos hs (v0 k); simp; linarith
    | cons t l ih =>
      intro P Q p chain k s c hs hP hk
      cases p with
      | cons hK hS hT p' =>
        have sv := mul_nonpos_of_nonneg_of_nonpos hs (v0 k)
        have hk' : s = 0 ∨ k ≠ t.j := hk t rfl
        cases l with
        | nil =>
          -- last step
          simp only [excess_cons, excess_nil, add_zero]
          have dq : t.d = (P + t.d) + -P := by abel
          rcases hk' with s0 | kj
          · have : P = cst c := by rw [hP, s0, zero_smul, zero_add]
            have hd : InRegion t.j t.d := by
              have e2 : P + t.d = t.d + cst c := by rw [this, add_comm]
              rw [e2, region_shift] at hT
              exact hT
            have := one_step h hK hd
            rw [s0, zero_mul]; linarith
          · obtain ⟨x, xj, xk, all⟩ := others t.j k kj
            set u := P + t.d with hu
            set p1 := u t.j - u k with hp1
            set q1 := u t.j - u x with hq1
            have p0 : 0 ≤ p1 := sub_nonneg.2 (hT k)
            have q0 : 0 ≤ q1 := sub_nonneg.2 (hT x)
            have hd : t.d = (p1 - s) • ρ k + q1 • ρ x + cst (u t.j - c) := by
              funext i
              have : t.d i = u i - (s * ρ k i + c) := by
                have := congrFun hP i
                simp only [cst, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
                rw [hu, Pi.add_apply, this]; ring
              rw [this]
              rcases all i with rfl | rfl | rfl
              · simp [ρ, cst, Pi.single_apply, kj.symm, xj.symm]
              · simp [ρ, cst, Pi.single_apply, xk.symm, hp1]; ring
              · simp [ρ, cst, Pi.single_apply, xk, hq1]
            have hK' := hC.shift (-(u t.j - c)) (hd ▸ hK)
            have cancel : (p1 - s) • ρ k + q1 • ρ x + cst (u t.j - c) + cst (-(u t.j - c))
                = (p1 - s) • ρ k + q1 • ρ x := by
              funext i; simp only [cst, Pi.add_apply]; ring
            rw [cancel] at hK'
            rcases le_total p1 s with m | m
            · obtain ⟨δ, hδ, hj⟩ := cases3 t.j k kj
              have xd : x = k + δ := by
                have : ∀ j k x δ : Fin 3, x ≠ j → x ≠ k → δ ≠ 0 → j = k + 2*δ → x = k + δ := by
                  decide
                exact this _ _ _ _ xj xk hδ hj
              have form : (p1 - s) • ρ k + q1 • ρ x = q1 • ρ (k+δ) - (s - p1) • ρ k := by
                rw [xd]; module
              rw [form, hj] at hK'
              have := e k δ hδ (s - p1) q1 _ (by linarith) q0 hK'
              have a1 := mul_nonpos_of_nonneg_of_nonpos q0 (v0 (k+δ))
              have a2 := mul_nonpos_of_nonneg_of_nonpos p0 (v0 k)
              nlinarith
            · have := one_step h hK' (region_two kj xj (by linarith) q0)
              linarith
        | cons t' m =>
          rw [List.isChain_cons_cons] at chain
          have nxt : InRegion t'.j (P + t.d) := by
            cases p' with
            | cons _ a _ _ => exact a
          obtain ⟨y, s', c', y1, y2, hs', hy⟩ := junction chain.1 hT nxt
          have rest := ih _ _ p' chain.2 y s' c' hs' hy (fun u hu => by
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hu
            exact Or.inr (hu ▸ y2))
          rw [excess_cons]
          have hd : t.d = s' • ρ y - s • ρ k + cst (c' - c) := by
            have : t.d = (P + t.d) - P := by abel
            rw [this, hy, hP]; funext i; simp [cst]; ring
          have hK' := hC.shift (-(c' - c)) (hd ▸ hK)
          have cancel : s' • ρ y - s • ρ k + cst (c' - c) + cst (-(c' - c))
              = s' • ρ y - s • ρ k := by
            funext i; simp only [cst, Pi.add_apply]; ring
          rw [cancel] at hK'
          -- normalise the start when it is the centre
          obtain ⟨k1, k1j, hK1, vk⟩ : ∃ k1, k1 ≠ t.j ∧ K t.j (s' • ρ y - s • ρ k1) t.z ∧
              s * v k1 = s * v k := by
            rcases hk' with s0 | kj
            · refine ⟨y, y1, ?_, by rw [s0]; ring⟩
              rw [s0] at hK' ⊢; simpa using hK'
            · exact ⟨k, kj, hK', rfl⟩
          have step : t.z ≤ s' * v y - s * v k1 := by
            by_cases ek : y = k1
            · subst ek
              rcases le_total s s' with m1 | m1
              · rcases m1.eq_or_lt with m2 | m2
                · rw [← m2, sub_self] at hK1
                  have := zero_move h hK1
                  rw [← m2]; linarith
                · have u : 0 < s' - s := by linarith
                  have q := hC.smul (inv_nonneg.2 u.le) hK1
                  rw [← sub_smul, smul_smul, inv_mul_cancel₀ u.ne', one_smul] at q
                  have := mul_le_mul_of_nonneg_left (f y _ _ y1 q) u.le
                  rw [← mul_assoc, mul_inv_cancel₀ u.ne', one_mul] at this
                  linarith
              · rcases m1.eq_or_lt with m2 | m2
                · rw [m2, sub_self] at hK1
                  have := zero_move h hK1
                  rw [m2]; linarith
                · have u : 0 < s - s' := by linarith
                  have q := hC.smul (inv_nonneg.2 u.le) hK1
                  have : (s - s')⁻¹ • (s' • ρ y - s • ρ y) = -ρ y := by
                    rw [← sub_smul, smul_smul, show s' - s = -(s - s') by ring, mul_neg,
                      inv_mul_cancel₀ u.ne', neg_one_smul]
                  rw [this] at q
                  have := mul_le_mul_of_nonneg_left (b y _ _ y1 q) u.le
                  rw [← mul_assoc, mul_inv_cancel₀ u.ne', one_mul] at this
                  linarith
            · obtain ⟨δ, hδ, hj⟩ := cases3 t.j k1 k1j
              have yd : y = k1 + δ := by
                have : ∀ j k x δ : Fin 3, x ≠ j → x ≠ k → δ ≠ 0 → j = k + 2*δ → x = k + δ := by
                  decide
                exact this _ _ _ _ y1 ek hδ hj
              rw [yd, hj] at hK1
              rw [yd]
              exact e k1 δ hδ s s' _ hs hs' hK1
          linarith
  obtain ⟨l', p', el, c⟩ := merge hC p
  have := main l' 0 Q p' c 0 0 0 le_rfl (by funext i; simp [cst]) (fun _ _ => Or.inl rfl)
  rw [← el]; simpa using this

/-! ### The game -/

variable {M : ℕ} (uL : Fin M → V3) (uO : Fin M → Fin 3 → ℝ) (c : ℝ)

structure GStep (M : ℕ) where
  α : Fin M → ℝ
  t : ℝ
  j : Fin 3

def move (s : GStep M) (P : V3) : V3 := P + s.t • ∑ a, s.α a • uL a
def value (s : GStep M) : ℝ := ∑ a, s.α a * uO a s.j
def time (l : List (GStep M)) : ℝ := (l.map (·.t)).sum
def gain (l : List (GStep M)) : ℝ := (l.map fun s => s.t * value uO s).sum

structure Legal (s : GStep M) (P : V3) : Prop where
  nonneg : ∀ a, 0 ≤ s.α a
  sum_one : ∑ a, s.α a = 1
  t_nonneg : 0 ≤ s.t
  start : InRegion s.j P
  stop : InRegion s.j (move uL s P)

inductive GPath : V3 → List (GStep M) → V3 → Prop
  | nil (P) : GPath P [] P
  | cons {P s l Q} : Legal uL s P → GPath (move uL s P) l Q → GPath P (s :: l) Q

def GK (j : Fin 3) (d : V3) (z : ℝ) : Prop :=
  ∃ w : Fin M → ℝ, (∀ a, 0 ≤ w a) ∧ (∃ e, d = ∑ a, w a • uL a + cst e) ∧
    z = ∑ a, w a * (uO a j - c)

lemma GK_cones (span : ∀ v : V3, ∃ w : Fin M → ℝ, (∀ a, 0 ≤ w a) ∧ ∑ a, w a • uL a = v) :
    Cones (GK uL uO c) where
  add := by
    rintro j d z d' z' ⟨w, hw, ⟨e, rfl⟩, rfl⟩ ⟨w', hw', ⟨e', rfl⟩, rfl⟩
    refine ⟨w + w', fun a => add_nonneg (hw a) (hw' a), ⟨e + e', ?_⟩, ?_⟩
    · have : cst (e + e') = cst e + cst e' := rfl
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, this]; abel
    · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  smul := by
    rintro j d z a ha ⟨w, hw, ⟨e, rfl⟩, rfl⟩
    refine ⟨fun i => a * w i, fun i => mul_nonneg ha (hw i), ⟨a * e, ?_⟩, ?_⟩
    · have : cst (a * e) = a • cst e := rfl
      simp only [this, smul_add, Finset.smul_sum, smul_smul]
    · simp only [Finset.mul_sum, mul_assoc]
  shift := by
    rintro j d z e' ⟨w, hw, ⟨e, rfl⟩, rfl⟩
    refine ⟨w, hw, ⟨e + e', ?_⟩, rfl⟩
    have : cst (e + e') = cst e + cst e' := rfl
    rw [this, add_assoc]
  total := by
    intro j d
    obtain ⟨w, hw, h⟩ := span d
    refine ⟨_, w, hw, ⟨0, ?_⟩, rfl⟩
    have : cst 0 = 0 := rfl
    rw [h, this, add_zero]

/-- a game path gives an abstract path with the same excess gain over `c` -/
lemma to_abstract {P l Q} (p : GPath uL P l Q) :
    ∃ l', Path (GK uL uO c) P l' Q ∧ excess l' = gain uO l - c * time l := by
  induction p with
  | nil P => exact ⟨[], Path.nil _, by simp [gain, time]⟩
  | @cons P s l Q hs _ ih =>
    obtain ⟨l', p', e⟩ := ih
    refine ⟨⟨s.j, s.t • ∑ a, s.α a • uL a, s.t * value uO s - c * s.t⟩ :: l',
      Path.cons ?_ hs.start hs.stop p', ?_⟩
    · refine ⟨fun a => s.t * s.α a, fun a => mul_nonneg hs.t_nonneg (hs.nonneg a), ⟨0, ?_⟩, ?_⟩
      · have : cst 0 = 0 := rfl
        simp only [this, add_zero, Finset.smul_sum, smul_smul]
      · simp only [value, mul_sub, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
          ← Finset.sum_mul, hs.sum_one, one_mul, mul_comm c]
    · simp only [excess_cons, e, gain, time, List.map_cons, List.sum_cons]; ring

/-- and conversely, up to adding constants to the states -/
lemma to_game (hM : 0 < M) {P l Q} (p : Path (GK uL uO c) P l Q) : ∀ e : ℝ,
    ∃ (l' : List (GStep M)) (e' : ℝ), GPath uL (P + cst e) l' (Q + cst e') ∧
      excess l = gain uO l' - c * time l' ∧ l'.map (·.j) = l.map (·.j) := by
  induction p with
  | nil P => intro e; exact ⟨[], e, GPath.nil _, by simp [gain, time], rfl⟩
  | @cons P l Q s hK hP hQ _ ih =>
    intro e
    obtain ⟨w, hw, ⟨e0, hd⟩, hz⟩ := hK
    set t := ∑ a, w a with ht
    have t0 : 0 ≤ t := Finset.sum_nonneg fun a _ => hw a
    obtain ⟨α, hα, h1, hwα⟩ : ∃ α : Fin M → ℝ, (∀ a, 0 ≤ α a) ∧ ∑ a, α a = 1 ∧
        ∀ a, w a = t * α a := by
      rcases t0.eq_or_lt with h | h
      · refine ⟨Pi.single ⟨0, hM⟩ 1, fun a => ?_, by simp, fun a => ?_⟩
        · rw [Pi.single_apply]; split <;> norm_num
        · rw [← h, zero_mul]
          exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hw a).1 (ht ▸ h.symm) a
            (Finset.mem_univ a)
      · refine ⟨fun a => w a / t, fun a => div_nonneg (hw a) t0, ?_, fun a => ?_⟩
        · rw [← Finset.sum_div, ← ht, div_self h.ne']
        · rw [mul_div_cancel₀ _ h.ne']
    let g : GStep M := ⟨α, t, s.j⟩
    have mv : move uL g (P + cst e) = P + s.d + cst (e - e0) := by
      have : ∑ a, w a • uL a = t • ∑ a, α a • uL a := by
        simp only [Finset.smul_sum, smul_smul, ← hwα]
      have c1 : cst (e - e0) = cst e - cst e0 := rfl
      show P + cst e + t • ∑ a, α a • uL a = _
      rw [← this, hd, c1]; abel
    obtain ⟨l', e', p', ex, js⟩ := ih (e - e0)
    refine ⟨g :: l', e', GPath.cons ⟨hα, h1, t0, (region_shift _).2 hP, ?_⟩ (mv ▸ p'), ?_, ?_⟩
    · rw [mv]; exact (region_shift _).2 hQ
    · have v : t * value uO g = ∑ a, w a * uO a s.j := by
        simp only [value, g, Finset.mul_sum, ← mul_assoc, ← hwα]
      have zz : s.z = t * value uO g - c * t := by
        rw [v, hz, ht, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      simp only [excess_cons, ex, gain, time, List.map_cons, List.sum_cons, zz]
      simp only [g]; ring
    · simp [js, g]

/-- **Conjecture 11, supremum form, three learner actions.** If `c` bounds the average utility of
every path of at most three steps in distinct regions that starts at the origin (all coordinates
equal) or goes from `P` to `λP` with `λ ≥ 1`, then `c` bounds the average utility of every policy
from the origin, with any number of steps. -/
theorem conjecture11_three_actions (hM : 0 < M)
    (span : ∀ v : V3, ∃ w : Fin M → ℝ, (∀ a, 0 ≤ w a) ∧ ∑ a, w a • uL a = v)
    (short : ∀ (l : List (GStep M)) (P Q : V3), GPath uL P l Q → l.length ≤ 3 →
      (l.map (·.j)).Nodup →
      ((∃ e, P = cst e) ∨ ∃ lam e : ℝ, 1 ≤ lam ∧ Q = lam • P + cst e) →
      gain uO l ≤ c * time l)
    {l : List (GStep M)} {Q : V3} (p : GPath uL 0 l Q) : gain uO l ≤ c * time l := by
  have ok : ShortOK (GK uL uO c) := by
    intro l P Q p hl hn form
    obtain ⟨l', e', p', ex, js⟩ := to_game uL uO c hM p 0
    have z : cst 0 = 0 := rfl
    rw [z, add_zero] at p'
    have len : l'.length = l.length := by simpa using congrArg List.length js
    have := short l' P (Q + cst e') p' (len ▸ hl) (js ▸ hn) (by
      rcases form with ⟨d, h⟩ | ⟨lam, d, h1, h2⟩
      · exact Or.inl ⟨d, h⟩
      · refine Or.inr ⟨lam, d + e', h1, ?_⟩
        have : cst (d + e') = cst d + cst e' := rfl
        rw [h2, this, add_assoc])
    linarith
  obtain ⟨l', p', e⟩ := to_abstract uL uO c p
  have := all_paths (GK_cones uL uO c span) ok p'
  linarith

end Conj11Three

#print axioms Conj11Three.all_paths
#print axioms Conj11Three.conjecture11_three_actions
