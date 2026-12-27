import Mathlib

/-!
Signed Choquet risk sharing: a Pareto optimal allocation that is not λ-optimal for any λ ≥ 0, λ ≠ 0.
Two agents, total risk X = 1_A with P(A) = 1/2, continuous piecewise linear distortions.
-/

open MeasureTheory Set Finset

namespace Choquet

/-! ## The distortion functions -/

/-- node values of the first distortion at k/6 -/
def N1 : ℕ → ℤ | 3 => 2 | 4 => 1 | 5 => 2 | _ => 0
/-- node values of the second distortion at k/6 -/
def N2 : ℕ → ℤ | 1 => 2 | 2 => 2 | 3 => 1 | 5 => 1 | _ => 0

/-- tents of slope 200 (per unit of `6t`) around the node values -/
noncomputable def tent (N : ℕ → ℤ) (t : ℝ) : ℝ :=
  (range 7).inf' ⟨0, by simp⟩ (fun k => (N k : ℝ) + 200 * |6 * t - k|)

noncomputable def h1 : ℝ → ℝ := tent N1
noncomputable def h2 : ℝ → ℝ := tent N2

lemma tent_cont (N : ℕ → ℤ) : Continuous (tent N) := by
  unfold tent
  apply Continuous.finset_inf'_apply
  intro i _; fun_prop

lemma tent_node (N : ℕ → ℤ) (hN : ∀ k < 7, 0 ≤ N k ∧ N k ≤ 2) (j : ℕ) (hj : j < 7)
    (w : ℝ) (hw : |w - j| ≤ 1/100) : tent N (w/6) = N j + 200 * |w - j| := by
  have h6 : 6 * (w/6) = w := by ring
  apply le_antisymm
  · refine (inf'_le _ (mem_range.2 hj)).trans ?_
    rw [h6]
  · apply le_inf'
    intro k hk
    rw [h6]
    by_cases hkj : k = j
    · subst hkj; rfl
    · have h1 : (1:ℝ) ≤ |(j:ℝ) - k| := by
        have : (1:ℤ) ≤ |(j:ℤ) - k| := Int.one_le_abs (by omega)
        exact_mod_cast this
      have h2 : |(j:ℝ) - k| ≤ |w - j| + |w - k| := by
        calc |(j:ℝ) - k| ≤ |(j:ℝ) - w| + |w - k| := abs_sub_le _ _ _
          _ = _ := by rw [abs_sub_comm]
      have a := (hN k (mem_range.1 hk)).1
      have b := (hN j hj).2
      have a' : (0:ℝ) ≤ N k := by exact_mod_cast a
      have b' : (N j : ℝ) ≤ 2 := by exact_mod_cast b
      linarith

lemma tent_nonneg (N : ℕ → ℤ) (hN : ∀ k < 7, 0 ≤ N k) (t : ℝ) : 0 ≤ tent N t := by
  apply le_inf'
  intro k hk
  have : (0:ℝ) ≤ N k := by exact_mod_cast hN k (mem_range.1 hk)
  positivity

/-- a value below 2 forces the argument to be 1/100-close to a node -/
lemma tent_near (N : ℕ → ℤ) (hN : ∀ k < 7, 0 ≤ N k) (w : ℝ) (h : tent N (w/6) < 2) :
    ∃ j < 7, |w - (j:ℕ)| ≤ 1/100 := by
  obtain ⟨k, hk, e⟩ := exists_mem_eq_inf' (s := range 7) ⟨0, by simp⟩
    (fun k => (N k : ℝ) + 200 * |6 * (w/6) - k|)
  unfold tent at h
  rw [e, show 6 * (w/6) = w by ring] at h
  refine ⟨k, mem_range.1 hk, ?_⟩
  have : (0:ℝ) ≤ N k := by exact_mod_cast hN k (mem_range.1 hk)
  linarith

lemma N1_bd : ∀ k < 7, 0 ≤ N1 k ∧ N1 k ≤ 2 := by decide
lemma N2_bd : ∀ k < 7, 0 ≤ N2 k ∧ N2 k ≤ 2 := by decide
lemma h1_zero : h1 0 = 0 := by
  have := tent_node N1 N1_bd 0 (by norm_num) 0 (by norm_num)
  simpa [h1, N1] using this
lemma h2_zero : h2 0 = 0 := by
  have := tent_node N2 N2_bd 0 (by norm_num) 0 (by norm_num)
  simpa [h2, N2] using this
lemma h1_one : h1 1 = 0 := by
  have := tent_node N1 N1_bd 6 (by norm_num) 6 (by norm_num)
  norm_num [N1] at this; exact this
lemma h2_one : h2 1 = 0 := by
  have := tent_node N2 N2_bd 6 (by norm_num) 6 (by norm_num)
  norm_num [N2] at this; exact this

/-! ## The combinatorial core

A *layer* is a sequence `z : ℤ → ℝ` with `z (n+2) ≤ z n`, equal to 3 far left and 0 far right.
`w n = z n + z (n+1)`; agent 1 pays at even `n`, agent 2 at odd `n`. -/

structure Layer (M : ℤ) (z : ℤ → ℝ) : Prop where
  anti : ∀ n, z (n+2) ≤ z n
  left : ∀ n ≤ -M, z n = 3
  right : ∀ n ≥ M, z n = 0

/-- the two agents' distortions as functions of `w = 6·(probability)` -/
noncomputable def H (w : ℝ) : ℝ := h1 (w/6)
noncomputable def G (w : ℝ) : ℝ := h2 (1 - w/6)
def NG : ℕ → ℤ := fun k => N2 (6 - k)
lemma NG_bd : ∀ k < 7, 0 ≤ NG k ∧ NG k ≤ 2 := by decide

lemma H_node (j : ℕ) (hj : j < 7) (w : ℝ) (hw : |w - j| ≤ 1/100) :
    H w = N1 j + 200 * |w - j| := tent_node N1 N1_bd j hj w hw

lemma G_node (j : ℕ) (hj : j < 7) (w : ℝ) (hw : |w - j| ≤ 1/100) :
    G w = NG j + 200 * |w - j| := by
  have e : (6 - w) - ((6 - j : ℕ) : ℝ) = -(w - j) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have := tent_node N2 N2_bd (6 - j) (by omega) (6 - w) (by rw [e, abs_neg]; exact hw)
  rw [e, abs_neg] at this
  unfold G h2 NG
  rw [show 1 - w/6 = (6 - w)/6 by ring]; exact this

lemma H_nonneg (w : ℝ) : 0 ≤ H w := tent_nonneg N1 (fun k hk => (N1_bd k hk).1) _
lemma G_nonneg (w : ℝ) : 0 ≤ G w := tent_nonneg N2 (fun k hk => (N2_bd k hk).1) _

lemma H_near (w : ℝ) (h : H w < 2) : ∃ j < 7, |w - (j:ℕ)| ≤ 1/100 :=
  tent_near N1 (fun k hk => (N1_bd k hk).1) w h

lemma G_near (w : ℝ) (h : G w < 2) : ∃ j < 7, |w - (j:ℕ)| ≤ 1/100 := by
  have h' : tent N2 ((6 - w)/6) < 2 := by
    unfold G h2 at h; rwa [show 1 - w/6 = (6 - w)/6 by ring] at h
  obtain ⟨j, hj, hb⟩ := tent_near N2 (fun k hk => (N2_bd k hk).1) _ h'
  refine ⟨6 - j, by omega, ?_⟩
  rw [Nat.cast_sub (by omega)]
  rw [show w - (((6:ℕ):ℝ) - j) = -((6 - w) - j) by push_cast; ring, abs_neg]
  exact hb

/-- the integer layer obtained by rounding every `w n` to its node -/
structure Rounded (M : ℤ) (z : ℤ → ℝ) (c : ℤ → ℤ) (g : ℤ → ℕ) : Prop where
  g_lt : ∀ n, g n < 7
  close : ∀ n, |z n + z (n+1) - g n| ≤ 1/100
  sum : ∀ n, c n + c (n+1) = g n
  near : ∀ n, |z n - c n| ≤ 13/100
  anti : ∀ n, c (n+2) ≤ c n
  left : ∀ n ≤ -M-1, c n = 3
  right : ∀ n ≥ M, c n = 0

lemma rounding {M : ℤ} {z : ℤ → ℝ} (L : Layer M z) (g : ℤ → ℕ) (g_lt : ∀ n, g n < 7)
    (close : ∀ n, |z n + z (n+1) - g n| ≤ 1/100) : ∃ c, Rounded M z c g := by
  -- alternating sums of `g`, taken from the right end
  let S : ℕ → ℤ → ℤ := fun m => Nat.rec (motive := fun _ => ℤ → ℤ) (fun _ => 0)
    (fun _ f n => (g n : ℤ) - f (n+1)) m
  let c : ℤ → ℤ := fun n => S (M - n).toNat n
  have g_big : ∀ n ≥ M, g n = 0 := by
    intro n hn
    have h := close n
    rw [L.right n hn, L.right (n+1) (by omega)] at h
    simp at h
    have : (g n : ℝ) < 1 := by linarith
    exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast this)
  have c_big : ∀ n ≥ M, c n = 0 := by
    intro n hn
    show S (M - n).toNat n = 0
    rw [show (M - n).toNat = 0 by omega]
    rfl
  have c_sum : ∀ n, c n + c (n+1) = g n := by
    intro n
    by_cases hn : n ≥ M
    · rw [c_big n hn, c_big (n+1) (by omega), g_big n hn]; rfl
    · have e : (M - n).toNat = (M - (n+1)).toNat + 1 := by omega
      have : c n = (g n : ℤ) - c (n+1) := by
        show S (M - n).toNat n = _
        rw [e]
      omega
  have g_anti : ∀ n, g (n+1) ≤ g n := by
    intro n
    have h1 := abs_le.1 (close n)
    have h2 := abs_le.1 (close (n+1))
    have a := L.anti n
    rw [show n+1+1 = n+2 by ring] at h2
    have : (g (n+1) : ℝ) < g n + 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
    have : g (n+1) < g n + 1 := by exact_mod_cast this
    omega
  -- error bound, by induction from the right
  have err : ∀ k : ℕ, ∀ n : ℤ, M - n ≤ k →
      -(2 * (g n : ℝ) / 100) ≤ z n - c n ∧
      z n - c n ≤ (z n + z (n+1) - g n) + 2 * (g n : ℝ) / 100 := by
    intro k
    induction k with
    | zero =>
      intro n hn
      have hn' : n ≥ M := by omega
      rw [L.right n hn', L.right (n+1) (by omega), c_big n hn', g_big n hn']
      norm_num
    | succ k ih =>
      intro n hn
      have h := ih (n+1) (by omega)
      have hs : (c n : ℝ) + c (n+1) = g n := by exact_mod_cast c_sum n
      have a := L.anti n
      have hg := g_anti n
      have e1 := abs_le.1 (close n)
      have e2 := abs_le.1 (close (n+1))
      rw [show n+1+1 = n+2 by ring] at h e2
      rcases hg.lt_or_eq with hlt | heq
      · have : (g (n+1) : ℝ) + 1 ≤ g n := by exact_mod_cast hlt
        constructor <;> linarith [h.1, h.2, e1.1, e1.2, e2.1, e2.2]
      · rw [heq] at h e2
        constructor <;> linarith [h.1, h.2, e1.1, e1.2, e2.1, e2.2]
  have near : ∀ n, |z n - c n| ≤ 13/100 := by
    intro n
    have h := err (M - n).toNat n (by omega)
    have e := abs_le.1 (close n)
    have : (g n : ℝ) ≤ 6 := by exact_mod_cast Nat.le_of_lt_succ (g_lt n)
    have : (0:ℝ) ≤ g n := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith [h.1, h.2, e.1, e.2]
  refine ⟨c, g_lt, close, c_sum, near, ?_, ?_, c_big⟩
  · intro n
    have h1 := abs_le.1 (near n)
    have h2 := abs_le.1 (near (n+2))
    have a := L.anti n
    have : (c (n+2) : ℝ) < c n + 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
    have : c (n+2) < c n + 1 := by exact_mod_cast this
    omega
  · intro n hn
    have h := abs_le.1 (near n)
    rw [L.left n (by omega)] at h
    have a : (2:ℝ) < c n := by linarith [h.1, h.2]
    have b : (c n : ℝ) < 4 := by linarith [h.1, h.2]
    have a' : 2 < c n := by exact_mod_cast a
    have b' : c n < 4 := by exact_mod_cast b
    omega

/-- the first index at which a rounded layer leaves the value 3 -/
lemma first_drop {M : ℤ} {z : ℤ → ℝ} {c : ℤ → ℤ} {g : ℤ → ℕ} (R : Rounded M z c g) (hM : 0 ≤ M) :
    (∀ n, 0 ≤ c n) ∧ ∃ p : ℤ, (∀ n ≤ p, c n = 3) ∧ 0 ≤ c (p+1) ∧ c (p+1) < 3 := by
  have mono : ∀ (n : ℤ) (k : ℕ), c (n + 2*k) ≤ c n := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      have := R.anti (n + 2*k)
      rw [show n + 2*((k+1:ℕ):ℤ) = n + 2*k + 2 by push_cast; ring]
      omega
  have le3 : ∀ n, c n ≤ 3 := by
    intro n
    have h := mono (n - 2*((n+M+1).toNat : ℤ)) (n+M+1).toNat
    rw [sub_add_cancel, R.left (n - 2*((n+M+1).toNat : ℤ)) (by omega)] at h; exact h
  have ge0 : ∀ n, 0 ≤ c n := by
    intro n
    have h := mono n (M-n).toNat
    rw [R.right _ (by omega)] at h; exact h
  have ex : ∃ k : ℕ, c (-M-1 + k) ≠ 3 := by
    refine ⟨(2*M+1).toNat, ?_⟩
    rw [R.right _ (by omega)]; decide
  classical
  have hk := Nat.find_spec ex
  have hpos : Nat.find ex ≠ 0 := by
    intro h0
    rw [h0] at hk
    exact hk (by rw [R.left _ (by omega)])
  refine ⟨ge0, -M-1 + (Nat.find ex : ℤ) - 1, ?_, ge0 _, ?_⟩
  · intro n hn
    by_cases h : n ≤ -M-1
    · exact R.left n h
    · have hlt : (n - (-M-1)).toNat < Nat.find ex := by omega
      have := Nat.find_min ex hlt
      rw [show -M-1 + ((n - (-M-1)).toNat : ℤ) = n by omega] at this
      exact not_not.1 this
  · rw [sub_add_cancel]; exact lt_of_le_of_ne (le3 _) hk

/-- **The two kinds of cheap layers can never occur in one allocation.** -/
lemma incompatible {M : ℤ} (hM : 0 ≤ M) {z z' : ℤ → ℝ} {c c' : ℤ → ℤ} {g g' : ℤ → ℕ}
    (R : Rounded M z c g) (R' : Rounded M z' c' g')
    -- `c` pays nothing to agent 2 (odd) and at most 1 to agent 1 (even)
    (qO : ∀ n, n % 2 = 1 → NG (g n) = 0) (qE : ∀ n, n % 2 = 0 → N1 (g n) ≤ 1)
    -- `c'` pays nothing to agent 1 and at most 1 to agent 2
    (pE : ∀ n, n % 2 = 0 → N1 (g' n) = 0) (pO : ∀ n, n % 2 = 1 → NG (g' n) ≤ 1)
    (chain : (∀ n, z n ≤ z' n ∧ z' n ≤ z (n-2)) ∨ (∀ n, z' n ≤ z n ∧ z n ≤ z' (n-2))) :
    False := by
  have tabQ : ∀ k < 7, 3 ≤ k → k ≤ 5 → (NG k = 0 → False) ∧ (N1 k ≤ 1 → k = 4) := by decide
  have tabQ' : ∀ k < 7, NG k = 0 → 1 ≤ k → k ≤ 4 → k = 2 := by decide
  have tabP : ∀ k < 7, 3 ≤ k → k ≤ 5 → (N1 k = 0 → False) ∧ (NG k ≤ 1 → k = 3) := by decide
  -- the rounded layers inherit the chain
  have cz : ∀ a b : ℤ, ∀ x y : ℝ, |x - a| ≤ 13/100 → |y - b| ≤ 13/100 → x ≤ y → a ≤ b := by
    intro a b x y hx hy h
    have h1 := abs_le.1 hx
    have h2 := abs_le.1 hy
    have : (a:ℝ) < b + 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
    have : a < b + 1 := by exact_mod_cast this
    omega
  have chain' : (∀ n, c n ≤ c' n ∧ c' n ≤ c (n-2)) ∨ (∀ n, c' n ≤ c n ∧ c n ≤ c' (n-2)) := by
    rcases chain with h | h
    · exact Or.inl fun n => ⟨cz _ _ _ _ (R.near n) (R'.near n) (h n).1,
        cz _ _ _ _ (R'.near n) (R.near (n-2)) (h n).2⟩
    · exact Or.inr fun n => ⟨cz _ _ _ _ (R'.near n) (R.near n) (h n).1,
        cz _ _ _ _ (R.near n) (R'.near (n-2)) (h n).2⟩
  -- shape of the first kind: 3,…,3 (up to an even index), 1, 1
  obtain ⟨cnn, p, hp, h0, h3⟩ := first_drop R hM
  have gp : (g p : ℤ) = 3 + c (p+1) := by rw [← R.sum p, hp p le_rfl]
  have t := tabQ (g p) (R.g_lt p) (by omega) (by omega)
  have peven : p % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one p with h | h
    · exact h
    · exact (t.1 (qO p h)).elim
  have c1 : c (p+1) = 1 := by have := t.2 (qE p peven); omega
  have c2 : c (p+2) = 1 := by
    have s := R.sum (p+1)
    rw [show p+1+1 = p+2 by ring, c1] at s
    have a := R.anti p
    rw [hp p le_rfl] at a
    have b := cnn (p+2)
    have t' := tabQ' (g (p+1)) (R.g_lt (p+1)) (qO (p+1) (by omega)) (by omega) (by omega)
    omega
  -- shape of the second kind: 3,…,3 (up to an odd index), 0, and 0 at all later even indices
  obtain ⟨cnn', r, hr, h0', h3'⟩ := first_drop R' hM
  have gr : (g' r : ℤ) = 3 + c' (r+1) := by rw [← R'.sum r, hr r le_rfl]
  have t' := tabP (g' r) (R'.g_lt r) (by omega) (by omega)
  have rodd : r % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one r with h | h
    · exact (t'.1 (pE r h)).elim
    · exact h
  have d1 : c' (r+1) = 0 := by have := t'.2 (pO r rodd); omega
  have dz : ∀ k : ℕ, c' (r+1+2*k) = 0 := by
    intro k
    induction k with
    | zero => simpa using d1
    | succ k ih =>
      have := R'.anti (r+1+2*k)
      have := cnn' (r+1+2*k+2)
      rw [show r+1+2*((k+1:ℕ):ℤ) = r+1+2*k+2 by push_cast; ring]
      omega
  have small : ∀ n, n % 2 = 0 → 1 ≤ c' n → n + 1 ≤ r := by
    intro n hn h
    by_contra hc
    have := dz ((n-(r+1))/2).toNat
    rw [show r+1+2*((((n-(r+1))/2).toNat : ℕ) : ℤ) = n by omega] at this
    omega
  rcases chain' with h | h
  · have a := (h (p+2)).1
    have b := small (p+2) (by omega) (by omega)
    have d := (h (p+3)).2
    rw [hr (p+3) (by omega), show p+3-2 = p+1 by ring, c1] at d
    omega
  · have a := (h (p+2)).2
    rw [show p+2-2 = p by ring, c2] at a
    have b := small p peven a
    have d := (h (p+1)).1
    rw [hr (p+1) b, c1] at d
    omega

/-! ## Signed Choquet integrals and the two-agent problem -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The signed Choquet integral (distortion riskmetric), formula (2) of Lauzier–Lin–Wang. -/
noncomputable def rho (h : ℝ → ℝ) (μ : Measure Ω) (W : Ω → ℝ) : ℝ :=
  (∫ x in Ioi (0:ℝ), h (μ.real {ω | x < W ω})) +
  ∫ x in Iic (0:ℝ), (h (μ.real {ω | x < W ω}) - h 1)

lemma rho_eq (h : ℝ → ℝ) (h1z : h 1 = 0) (μ : Measure Ω) (W : Ω → ℝ)
    (hi : Integrable (fun x => h (μ.real {ω | x < W ω}))) :
    rho h μ W = ∫ x, h (μ.real {ω | x < W ω}) := by
  unfold rho
  simp only [h1z, sub_zero]
  rw [add_comm, ← compl_Iic, integral_add_compl measurableSet_Iic hi]

lemma integrable_of_supp {f : ℝ → ℝ} {h : ℝ → ℝ} (hc : Continuous h) {p : ℝ → ℝ}
    (hp : Measurable p) (hb : ∀ x, p x ∈ Icc (0:ℝ) 1) (hf : ∀ x, f x = h (p x))
    (a b : ℝ) (hs : ∀ x, x ∉ Icc a b → f x = 0) : Integrable f := by
  have fm : Measurable f := by
    rw [show f = h ∘ p from funext hf]; exact hc.measurable.comp hp
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) hc.continuousOn
  have : IntegrableOn f (Icc a b) := by
    refine IntegrableOn.of_bound (by simp) fm.aestronglyMeasurable C (ae_of_all _ fun x => ?_)
    rw [hf]; exact hC _ (hb x)
  refine this.integrable_of_forall_notMem_eq_zero hs

lemma integral_layers (f : ℝ → ℝ) (hf : Integrable f) (M : ℕ)
    (hs : ∀ x, x ∉ Ioc (-(M:ℝ)) M → f x = 0) :
    IntervalIntegrable (fun u => ∑ k ∈ Finset.Ico (-(M:ℤ)) M, f (u + k)) volume 0 1 ∧
    ∫ x, f x = ∫ u in (0:ℝ)..1, ∑ k ∈ Finset.Ico (-(M:ℤ)) M, f (u + k) := by
  have ii : ∀ k : ℤ, IntervalIntegrable (fun u => f (u + k)) volume 0 1 :=
    fun k => (hf.comp_add_right (k:ℝ)).intervalIntegrable
  refine ⟨by simpa only [Finset.sum_fn] using IntervalIntegrable.sum (Finset.Ico (-(M:ℤ)) M) (fun k _ => ii k), ?_⟩
  rw [intervalIntegral.integral_finsetSum (fun k _ => ii k)]
  have e : ∀ n : ℕ, ∑ k ∈ Finset.Ico (-(M:ℤ)) (-(M:ℤ) + n), (∫ u in (0:ℝ)..1, f (u + k))
      = ∫ x in (-(M:ℝ))..(-(M:ℝ) + n), f x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have s : Finset.Ico (-(M:ℤ)) (-(M:ℤ) + (n+1:ℕ)) = insert (-(M:ℤ)+n) (Finset.Ico (-(M:ℤ)) (-(M:ℤ) + n)) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      rw [s, sum_insert (by simp), ih, intervalIntegral.integral_comp_add_right, add_comm,
        ← intervalIntegral.integral_add_adjacent_intervals (a := -(M:ℝ)) (b := -(M:ℝ)+n)
          (c := -(M:ℝ)+(n+1:ℕ)) hf.intervalIntegrable hf.intervalIntegrable]
      congr 2
      all_goals (push_cast; ring_nf)
  have := e (2*M)
  rw [show -(M:ℤ) + ((2*M:ℕ):ℤ) = M by push_cast; ring,
    show -(M:ℝ) + ((2*M:ℕ):ℝ) = M by push_cast; ring] at this
  rw [this, intervalIntegral.integral_of_le (by
    have : (0:ℝ) ≤ M := Nat.cast_nonneg M
    linarith), setIntegral_eq_integral_of_forall_compl_eq_zero hs]

/-- **Lower bound for every allocation** `(Y, 1_A - Y)`. -/
theorem lower_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Set Ω) (hA : MeasurableSet A)
    (hμA : μ.real A = 1/2) (Y : Ω → ℝ) (hY : Measurable Y) (K : ℕ) (hK : ∀ ω, |Y ω| ≤ K) :
    2 ≤ rho h1 μ Y + 2 * rho h2 μ (fun ω => A.indicator 1 ω - Y ω) ∨
    2 ≤ 2 * rho h1 μ Y + rho h2 μ (fun ω => A.indicator 1 ω - Y ω) := by
  classical
  set α : ℝ → ℝ := fun y => μ.real (A ∩ {ω | y ≤ Y ω}) with hα
  set β : ℝ → ℝ := fun y => μ.real (Aᶜ ∩ {ω | y ≤ Y ω}) with hβ
  have hAc : μ.real Aᶜ = 1/2 := by
    rw [measureReal_compl hA, hμA]; simp; norm_num
  have αanti : Antitone α := fun a b h =>
    measureReal_mono (inter_subset_inter_right _ fun ω (hω : b ≤ Y ω) => le_trans h hω)
  have βanti : Antitone β := fun a b h =>
    measureReal_mono (inter_subset_inter_right _ fun ω (hω : b ≤ Y ω) => le_trans h hω)
  have α0 : ∀ y, 0 ≤ α y := fun _ => measureReal_nonneg
  have β0 : ∀ y, 0 ≤ β y := fun _ => measureReal_nonneg
  have α1 : ∀ y, α y ≤ 1/2 := fun y => hμA ▸ measureReal_mono inter_subset_left
  have β1 : ∀ y, β y ≤ 1/2 := fun y => hAc ▸ measureReal_mono inter_subset_left
  have low : ∀ y : ℝ, y ≤ -(K:ℝ) → α y = 1/2 ∧ β y = 1/2 := by
    intro y hy
    have : {ω | y ≤ Y ω} = univ := eq_univ_of_forall fun ω => le_trans hy (abs_le.1 (hK ω)).1
    simp only [hα, hβ, this, inter_univ]; exact ⟨hμA, hAc⟩
  have high : ∀ y : ℝ, (K:ℝ) < y → α y = 0 ∧ β y = 0 := by
    intro y hy
    have : {ω | y ≤ Y ω} = ∅ := eq_empty_of_forall_notMem fun ω hω => by
      have := (abs_le.1 (hK ω)).2
      have : y ≤ Y ω := hω
      linarith
    simp only [hα, hβ, this, inter_empty]; simp
  -- the two integrands
  set f1 : ℝ → ℝ := fun y => h1 (α y + β y) with hf1
  set f2 : ℝ → ℝ := fun y => h2 (1 - (α (y+1) + β y)) with hf2
  have f1int : Integrable f1 := by
    refine integrable_of_supp (tent_cont N1) (p := fun y => α y + β y)
      (αanti.measurable.add βanti.measurable) (fun y => ⟨by linarith [α0 y, β0 y], by linarith [α1 y, β1 y]⟩)
      (fun _ => rfl) (-(K:ℝ)) K (fun y hy => ?_)
    show h1 (α y + β y) = 0
    by_cases h : y ≤ -(K:ℝ)
    · rw [(low y h).1, (low y h).2]; norm_num [h1_one]
    · have : (K:ℝ) < y := by
        by_contra c; exact hy ⟨by linarith, not_lt.1 c⟩
      rw [(high y this).1, (high y this).2, add_zero, h1_zero]
  have f2int : Integrable f2 := by
    refine integrable_of_supp (tent_cont N2) (p := fun y => 1 - (α (y+1) + β y))
      (measurable_const.sub ((αanti.measurable.comp (measurable_add_const 1)).add βanti.measurable))
      (fun y => ⟨by linarith [α1 (y+1), β1 y], by linarith [α0 (y+1), β0 y]⟩)
      (fun _ => rfl) (-(K:ℝ)-1) K (fun y hy => ?_)
    show h2 (1 - (α (y+1) + β y)) = 0
    by_cases h : y ≤ -(K:ℝ)-1
    · rw [(low (y+1) (by linarith)).1, (low y (by linarith)).2]; norm_num [h2_zero]
    · have : (K:ℝ) < y := by
        by_contra c; exact hy ⟨by linarith, not_lt.1 c⟩
      rw [(high (y+1) (by linarith)).1, (high y this).2]; norm_num [h2_one]
  -- agent 1
  have e1 : (fun x => h1 (μ.real {ω | x < Y ω})) =ᵐ[volume] f1 := by
    have hc : {x : ℝ | 0 < μ {ω | Y ω = x}}.Countable :=
      Measure.countable_meas_level_set_pos (μ := μ) hY
    filter_upwards [hc.ae_notMem volume] with x hx
    have z : μ {ω | Y ω = x} = 0 := le_antisymm (not_lt.1 hx) zero_le
    have s : μ.real {ω | x < Y ω} = μ.real {ω | x ≤ Y ω} := by
      apply measureReal_congr
      have : ∀ᵐ ω ∂μ, Y ω ≠ x := by
        rw [ae_iff]; simpa using z
      filter_upwards [this] with ω hω
      exact ⟨fun h => le_of_lt h, fun h => lt_of_le_of_ne h (Ne.symm hω)⟩
    show h1 _ = h1 _
    rw [s, ← measureReal_inter_add_sdiff (s := {ω | x ≤ Y ω}) hA]
    simp only [hα, hβ, sdiff_eq_compl_inter, Set.inter_comm]
  have r1 : rho h1 μ Y = ∫ y, f1 y := by
    rw [rho_eq h1 h1_one μ Y (f1int.congr e1.symm), integral_congr_ae e1]
  -- agent 2
  have e2 : (fun x => h2 (μ.real {ω | x < A.indicator 1 ω - Y ω})) = fun x => f2 (-x) := by
    funext x
    show h2 _ = h2 _
    congr 1
    have s : {ω | x < A.indicator 1 ω - Y ω} =
        (A \ (A ∩ {ω | -x+1 ≤ Y ω})) ∪ (Aᶜ \ (Aᶜ ∩ {ω | -x ≤ Y ω})) := by
      ext ω
      by_cases h : ω ∈ A
      · simp [h]; constructor <;> intro <;> linarith
      · simp [h]; constructor <;> intro <;> linarith
    have m : ∀ t : ℝ, MeasurableSet {ω | t ≤ Y ω} := fun t => hY measurableSet_Ici
    rw [s, measureReal_union (disjoint_compl_right.mono Set.sdiff_subset Set.sdiff_subset)
      (hA.compl.diff (hA.compl.inter (m _))), measureReal_sdiff inter_subset_left (hA.inter (m _)),
      measureReal_sdiff inter_subset_left (hA.compl.inter (m _)), hμA, hAc]
    simp only [hα, hβ]; ring
  have r2 : rho h2 μ (fun ω => A.indicator 1 ω - Y ω) = ∫ y, f2 y := by
    rw [rho_eq h2 h2_one μ _ (by rw [e2]; exact f2int.comp_neg), e2, integral_neg_eq_self]
  -- layers
  set M : ℕ := K+3 with hM
  have hMr : (M:ℝ) = K+3 := by rw [hM]; push_cast; ring
  have s1 : ∀ x, x ∉ Ioc (-(M:ℝ)) M → f1 x = 0 := by
    intro y hy
    show h1 (α y + β y) = 0
    by_cases h : y ≤ -(M:ℝ)
    · have := low y (by linarith)
      rw [this.1, this.2]; norm_num [h1_one]
    · have : (M:ℝ) < y := by
        by_contra c; exact hy ⟨not_le.1 h, not_lt.1 c⟩
      have := high y (by linarith)
      rw [this.1, this.2, add_zero, h1_zero]
  have s2 : ∀ x, x ∉ Ioc (-(M:ℝ)) M → f2 x = 0 := by
    intro y hy
    show h2 (1 - (α (y+1) + β y)) = 0
    by_cases h : y ≤ -(M:ℝ)
    · rw [(low (y+1) (by linarith)).1, (low y (by linarith)).2]; norm_num [h2_zero]
    · have : (M:ℝ) < y := by
        by_contra c; exact hy ⟨not_le.1 h, not_lt.1 c⟩
      rw [(high (y+1) (by linarith)).1, (high y (by linarith)).2]; norm_num [h2_one]
  obtain ⟨i1, t1⟩ := integral_layers f1 f1int M s1
  obtain ⟨i2, t2⟩ := integral_layers f2 f2int M s2
  set V1 : ℝ → ℝ := fun u => ∑ k ∈ Finset.Ico (-(M:ℤ)) M, f1 (u + k) with hV1
  set V2 : ℝ → ℝ := fun u => ∑ k ∈ Finset.Ico (-(M:ℤ)) M, f2 (u + k) with hV2
  rw [r1, r2, t1, t2]
  -- the layer at u
  set z : ℝ → ℤ → ℝ := fun u n => if n % 2 = 0 then 6 * α (u + (n/2 : ℤ)) else 6 * β (u + (n/2 : ℤ))
    with hz
  have zE : ∀ u k, z u (2*k) = 6 * α (u + k) := by
    intro u k
    simp only [hz]
    rw [if_pos (by omega), show 2*k/2 = k by omega]
  have zO : ∀ u k, z u (2*k+1) = 6 * β (u + k) := by
    intro u k
    simp only [hz]
    rw [if_neg (by omega), show (2*k+1)/2 = k by omega]
  have parity : ∀ n : ℤ, ∃ k, n = 2*k ∨ n = 2*k+1 := fun n => ⟨n/2, by omega⟩
  set N : ℤ := 2*(K:ℤ)+4 with hN
  have layer : ∀ u ∈ Ioc (0:ℝ) 1, Layer N (z u) := by
    intro u hu
    refine ⟨fun n => ?_, fun n hn => ?_, fun n hn => ?_⟩
    · obtain ⟨k, rfl | rfl⟩ := parity n
      · rw [show 2*k+2 = 2*(k+1) by ring, zE, zE]
        have := αanti (show u + (k:ℝ) ≤ u + ((k+1:ℤ):ℝ) by push_cast; linarith)
        linarith
      · rw [show 2*k+1+2 = 2*(k+1)+1 by ring, zO, zO]
        have := βanti (show u + (k:ℝ) ≤ u + ((k+1:ℤ):ℝ) by push_cast; linarith)
        linarith
    · obtain ⟨k, hk⟩ := parity n
      have : k ≤ -(K:ℤ)-2 := by omega
      have : (k:ℝ) ≤ -(K:ℝ)-2 := by exact_mod_cast this
      have l := low (u + k) (by linarith [hu.2])
      rcases hk with rfl | rfl
      · rw [zE, l.1]; norm_num
      · rw [zO, l.2]; norm_num
    · obtain ⟨k, hk⟩ := parity n
      have : (K:ℤ)+1 ≤ k := by omega
      have : (K:ℝ)+1 ≤ k := by exact_mod_cast this
      have l := high (u + k) (by linarith [hu.1])
      rcases hk with rfl | rfl
      · rw [zE, l.1, mul_zero]
      · rw [zO, l.2, mul_zero]
  have wE : ∀ u k, H (z u (2*k) + z u (2*k+1)) = f1 (u + k) := by
    intro u k
    rw [zE, zO]; unfold H; show h1 _ = h1 _; congr 1; ring
  have wO : ∀ u k, G (z u (2*k+1) + z u (2*k+1+1)) = f2 (u + k) := by
    intro u k
    rw [show 2*k+1+1 = 2*(k+1) by ring, zO, zE]; unfold G; show h2 _ = h2 _; congr 1
    rw [show u + ((k+1:ℤ):ℝ) = u + k + 1 by push_cast; ring]; ring
  have V1nn : ∀ u, 0 ≤ V1 u := fun u => sum_nonneg fun k _ => by
    rw [← wE]; exact H_nonneg _
  have V2nn : ∀ u, 0 ≤ V2 u := fun u => sum_nonneg fun k _ => by
    rw [← wO]; exact G_nonneg _
  have termE : ∀ u ∈ Ioc (0:ℝ) 1, ∀ k, H (z u (2*k) + z u (2*k+1)) ≤ V1 u ∧
      G (z u (2*k+1) + z u (2*k+1+1)) ≤ V2 u := by
    intro u hu k
    rw [wE, wO]
    by_cases h : k ∈ Finset.Ico (-(M:ℤ)) M
    · exact ⟨single_le_sum (f := fun k : ℤ => f1 (u + k)) (fun k _ => by rw [← wE]; exact H_nonneg _) h,
        single_le_sum (f := fun k : ℤ => f2 (u + k)) (fun k _ => by rw [← wO]; exact G_nonneg _) h⟩
    · have out : u + (k:ℝ) ∉ Ioc (-(M:ℝ)) M := by
        intro c
        apply h
        have a : ((-(M:ℤ) - 1 : ℤ):ℝ) < k := by push_cast; linarith [c.1, hu.2]
        have b : (k:ℝ) < ((M:ℤ):ℝ) := by push_cast; linarith [c.2, hu.1]
        have a' : -(M:ℤ) - 1 < k := by exact_mod_cast a
        have b' : k < (M:ℤ) := by exact_mod_cast b
        exact Finset.mem_Ico.2 (by omega)
      rw [s1 _ out, s2 _ out]; exact ⟨V1nn u, V2nn u⟩
  -- round a layer whose two values are below 2
  have rnd : ∀ u ∈ Ioc (0:ℝ) 1, V1 u < 2 → V2 u < 2 → ∃ c g, Rounded N (z u) c g ∧
      (∀ n, n % 2 = 0 → ((N1 (g n):ℤ):ℝ) ≤ V1 u) ∧
      (∀ n, n % 2 = 1 → ((NG (g n):ℤ):ℝ) ≤ V2 u) := by
    intro u hu h1' h2'
    have near : ∀ n : ℤ, ∃ j : ℕ, j < 7 ∧ |z u n + z u (n+1) - j| ≤ 1/100 := by
      intro n
      obtain ⟨k, rfl | rfl⟩ := parity n
      · exact H_near _ (lt_of_le_of_lt (termE u hu k).1 h1')
      · exact G_near _ (lt_of_le_of_lt (termE u hu k).2 h2')
    choose g g_lt close using near
    obtain ⟨c, R⟩ := rounding (layer u hu) g g_lt close
    refine ⟨c, g, R, fun n hn => ?_, fun n hn => ?_⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2*k := ⟨n/2, by omega⟩
      have := (termE u hu k).1
      rw [H_node _ (g_lt _) _ (close _)] at this
      linarith [abs_nonneg (z u (2*k) + z u (2*k+1) - g (2*k))]
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2*k+1 := ⟨n/2, by omega⟩
      have := (termE u hu k).2
      rw [G_node _ (g_lt _) _ (close _)] at this
      linarith [abs_nonneg (z u (2*k+1) + z u (2*k+1+1) - g (2*k+1))]
  -- the two kinds of cheap layers exclude each other
  have key : ∀ u ∈ Ioc (0:ℝ) 1, ∀ v ∈ Ioc (0:ℝ) 1,
      V1 u + 2 * V2 u < 2 → 2 * V1 v + V2 v < 2 → False := by
    intro u hu v hv hq hp
    have := V1nn u; have := V2nn u; have := V1nn v; have := V2nn v
    obtain ⟨c, g, R, a1, a2⟩ := rnd u hu (by linarith) (by linarith)
    obtain ⟨c', g', R', b1, b2⟩ := rnd v hv (by linarith) (by linarith)
    have toInt : ∀ (m k : ℤ), (m:ℝ) < k → m < k := fun m k h => by exact_mod_cast h
    refine incompatible (by omega) R R' (fun n hn => ?_) (fun n hn => ?_) (fun n hn => ?_)
      (fun n hn => ?_) ?_
    · have h : NG (g n) < 1 := toInt _ _ (by push_cast; linarith [a2 n hn])
      have := (NG_bd _ (R.g_lt n)).1; omega
    · have h : N1 (g n) < 2 := toInt _ _ (by push_cast; linarith [a1 n hn])
      omega
    · have h : N1 (g' n) < 1 := toInt _ _ (by push_cast; linarith [b1 n hn])
      have := (N1_bd _ (R'.g_lt n)).1; omega
    · have h : NG (g' n) < 2 := toInt _ _ (by push_cast; linarith [b2 n hn])
      omega
    · -- layers of one allocation are interleaved
      have mono : ∀ a b : ℝ, a ∈ Ioc (0:ℝ) 1 → b ∈ Ioc (0:ℝ) 1 → a ≤ b →
          ∀ n, z b n ≤ z a n ∧ z a n ≤ z b (n-2) := by
        intro a b ha hb hab n
        obtain ⟨k, rfl | rfl⟩ := parity n
        · rw [show 2*k-2 = 2*(k-1) by ring, zE, zE, zE]
          have x := αanti (show a + (k:ℝ) ≤ b + k by linarith)
          have y := αanti (show b + ((k-1:ℤ):ℝ) ≤ a + k by push_cast; linarith [ha.1, hb.2])
          exact ⟨by linarith, by linarith⟩
        · rw [show 2*k+1-2 = 2*(k-1)+1 by ring, zO, zO, zO]
          have x := βanti (show a + (k:ℝ) ≤ b + k by linarith)
          have y := βanti (show b + ((k-1:ℤ):ℝ) ≤ a + k by push_cast; linarith [ha.1, hb.2])
          exact ⟨by linarith, by linarith⟩
      rcases le_total u v with h | h
      · exact Or.inr (mono u v hu hv h)
      · exact Or.inl (mono v u hv hu h)
  -- integrate
  have const : ∫ _ in (0:ℝ)..1, (2:ℝ) = 2 := by simp
  by_cases all : ∀ u ∈ Ioc (0:ℝ) 1, 2 ≤ V1 u + 2 * V2 u
  · left
    have := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) zero_le_one
      (intervalIntegrable_const (c := (2:ℝ))) (i1.add (i2.const_mul 2))
      (fun u hu => all u (Ioo_subset_Ioc_self hu))
    rwa [const, intervalIntegral.integral_add i1 (i2.const_mul 2),
      intervalIntegral.integral_const_mul] at this
  · right
    push Not at all
    obtain ⟨u, hu, hq⟩ := all
    have := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) zero_le_one
      (intervalIntegrable_const (c := (2:ℝ))) ((i1.const_mul 2).add i2)
      (fun v hv => not_lt.1 fun hp => key u hu v (Ioo_subset_Ioc_self hv) hq hp)
    rwa [const, intervalIntegral.integral_add (i1.const_mul 2) i2,
      intervalIntegral.integral_const_mul] at this

/-! ## The counterexample -/

/-- integral of a distortion riskmetric whose integrand is a step -/
lemma rho_step (h : ℝ → ℝ) (h0 : h 0 = 0) (h1z : h 1 = 0) (μ : Measure Ω) (W : Ω → ℝ)
    (l r p v : ℝ) (hlr : l ≤ r) (hv : h p = v)
    (mid : ∀ x ∈ Set.Ico l r, μ.real {ω | x < W ω} = p)
    (out : ∀ x, x ∉ Set.Ico l r → h (μ.real {ω | x < W ω}) = 0) :
    rho h μ W = (r - l) * v := by
  have e : (fun x => h (μ.real {ω | x < W ω})) = (Set.Ico l r).indicator (fun _ => v) := by
    funext x
    by_cases hx : x ∈ Set.Ico l r
    · rw [indicator_of_mem hx, mid x hx, hv]
    · rw [indicator_of_notMem hx, out x hx]
  have hi : Integrable (fun x => h (μ.real {ω | x < W ω})) := by
    rw [e]; exact (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))
  rw [rho_eq h h1z μ W hi, e, integral_indicator_const v measurableSet_Ico]
  simp [measureReal_def, hlr]

/-- **Main theorem.** `(X/3, 2X/3)` is Pareto optimal among all bounded measurable allocations of
`X = 1_A`, but for no `λ ≥ 0`, `λ ≠ 0`, does it minimise `λ₁ρ_{h1}(X₁) + λ₂ρ_{h2}(X₂)`. -/
theorem counterexample (μ : Measure Ω) [IsProbabilityMeasure μ] (A E : Set Ω)
    (hA : MeasurableSet A) (hE : MeasurableSet E)
    (hμA : μ.real A = 1/2) (hμE : μ.real E = 1/3) (hAE : μ.real (A ∩ E) = 1/6) :
    let X : Ω → ℝ := A.indicator 1
    let V1 : (Ω → ℝ) → ℝ := fun Y => rho h1 μ Y
    let V2 : (Ω → ℝ) → ℝ := fun Y => rho h2 μ (fun ω => X ω - Y ω)
    let Z : Ω → ℝ := fun ω => X ω / 3
    let adm : (Ω → ℝ) → Prop := fun Y => Measurable Y ∧ ∃ K : ℕ, ∀ ω, |Y ω| ≤ K
    adm Z ∧ V1 Z = 2/3 ∧ V2 Z = 2/3 ∧
    (∀ Y, adm Y → V1 Y ≤ V1 Z → V2 Y ≤ V2 Z → V1 Y = V1 Z ∧ V2 Y = V2 Z) ∧
    (∀ l1 l2 : ℝ, 0 ≤ l1 → 0 ≤ l2 → (l1, l2) ≠ (0, 0) →
      ∃ Y, adm Y ∧ l1 * V1 Y + l2 * V2 Y < l1 * V1 Z + l2 * V2 Z) := by
  classical
  intro X V1 V2 Z adm
  have Xm : Measurable X := measurable_const.indicator hA
  have Xv : ∀ ω, X ω = if ω ∈ A then 1 else 0 := fun ω => by
    simp [X, indicator_apply]
  have p1 : h1 (1/2) = 2 := by
    have := tent_node N1 N1_bd 3 (by norm_num) 3 (by norm_num)
    norm_num [N1] at this; exact this
  have p2 : h2 (1/2) = 1 := by
    have := tent_node N2 N2_bd 3 (by norm_num) 3 (by norm_num)
    norm_num [N2] at this; exact this
  have p3 : h2 (2/3) = 0 := by
    have := tent_node N2 N2_bd 4 (by norm_num) 4 (by norm_num)
    norm_num [N2] at this; exact this
  have p4 : h1 (2/3) = 1 := by
    have := tent_node N1 N1_bd 4 (by norm_num) 4 (by norm_num)
    norm_num [N1] at this; exact this
  have p5 : h1 (1/6) = 0 := by
    have := tent_node N1 N1_bd 1 (by norm_num) 1 (by norm_num)
    norm_num [N1] at this; simpa [h1, one_div] using this
  -- scalings of the indicator of A
  have scale : ∀ (h : ℝ → ℝ), h 0 = 0 → h 1 = 0 → ∀ c : ℝ, 0 ≤ c → ∀ W : Ω → ℝ,
      (∀ ω, W ω = c * X ω) → rho h μ W = c * h (1/2) := by
    intro h h0 h1z c hc W hW
    have := rho_step h h0 h1z μ W 0 c (1/2) (h (1/2)) hc rfl
      (fun x hx => by
        have : {ω | x < W ω} = A := by
          ext ω
          change x < W ω ↔ ω ∈ A
          rw [hW, Xv]
          by_cases m : ω ∈ A
          · simp [m, hx.2]
          · simp [m, not_lt.2 hx.1]
        rw [this, hμA])
      (fun x hx => by
        rcases lt_or_ge x 0 with n | n
        · have : {ω | x < W ω} = Set.univ := Set.eq_univ_of_forall fun ω => by
            change x < W ω
            rw [hW, Xv]
            split_ifs <;> linarith
          rw [this]; simp [h1z]
        · have cx : c ≤ x := not_lt.1 fun l => hx ⟨n, l⟩
          have : {ω | x < W ω} = ∅ := eq_empty_of_forall_notMem fun ω (m : x < W ω) => by
            rw [hW, Xv] at m
            split_ifs at m <;> linarith
          rw [this]; simp [h0])
    simpa using this
  have Xb : ∀ ω, 0 ≤ X ω ∧ X ω ≤ 1 := fun ω => by rw [Xv]; split_ifs <;> norm_num
  have admZ : adm Z := ⟨Xm.div_const 3, 1, fun ω => by
    have := Xb ω
    simp only [Z, Nat.cast_one]; rw [abs_le]; constructor <;> linarith⟩
  have z1 : V1 Z = 2/3 := by
    show rho h1 μ Z = _
    rw [scale h1 h1_zero h1_one (1/3) (by norm_num) Z (fun ω => by simp only [Z]; ring), p1]; norm_num
  have z2 : V2 Z = 2/3 := by
    show rho h2 μ _ = _
    rw [scale h2 h2_zero h2_one (2/3) (by norm_num) _ (fun ω => by simp only [Z]; ring), p2]; norm_num
  -- allocation P = (0, X)
  have admP : adm (fun _ => 0) := ⟨measurable_const, 0, by simp⟩
  have P1 : V1 (fun _ => 0) = 0 := by
    show rho h1 μ _ = _
    rw [scale h1 h1_zero h1_one 0 le_rfl _ (fun ω => by ring)]; ring
  have P2 : V2 (fun _ => 0) = 1 := by
    show rho h2 μ _ = _
    rw [scale h2 h2_zero h2_one 1 (by norm_num) _ (fun ω => by ring), p2]; ring
  -- allocation Q = (X + 1_E, -1_E)
  set Q : Ω → ℝ := fun ω => X ω + E.indicator 1 ω with hQ
  have Ev : ∀ ω, E.indicator (1 : Ω → ℝ) ω = if ω ∈ E then 1 else 0 := fun ω => by
    simp [indicator_apply]
  have admQ : adm Q := ⟨Xm.add (measurable_const.indicator hE), 2, fun ω => by
    have := Xb ω
    simp only [Q, Ev, Nat.cast_ofNat]; rw [abs_le]; split_ifs <;> constructor <;> linarith⟩
  have Q2 : V2 Q = 0 := by
    show rho h2 μ (fun ω => X ω - Q ω) = 0
    have e : (fun ω => X ω - Q ω) = fun ω => -(if ω ∈ E then (1:ℝ) else 0) := by
      funext ω; simp only [Q, Ev]; ring
    rw [e]
    have hEc : μ.real Eᶜ = 2/3 := by
      rw [measureReal_compl hE, hμE]; simp; norm_num
    have := rho_step h2 h2_zero h2_one μ (fun ω => -(if ω ∈ E then (1:ℝ) else 0)) (-1) 0 (2/3) 0
      (by norm_num) p3
      (fun x hx => by
        have : {ω | x < -(if ω ∈ E then (1:ℝ) else 0)} = Eᶜ := by
          ext ω
          by_cases m : ω ∈ E
          · simp [m, not_lt.2 hx.1]
          · simpa [m] using hx.2
        rw [this, hEc])
      (fun x hx => by
        rcases lt_or_ge x (-1) with n | n
        · have : {ω | x < -(if ω ∈ E then (1:ℝ) else 0)} = Set.univ := Set.eq_univ_of_forall fun ω => by
            change x < -(if ω ∈ E then (1:ℝ) else 0); split_ifs <;> linarith
          rw [this]; simp [h2_one]
        · have cx : (0:ℝ) ≤ x := not_lt.1 fun l => hx ⟨n, l⟩
          have : {ω | x < -(if ω ∈ E then (1:ℝ) else 0)} = ∅ :=
            eq_empty_of_forall_notMem fun ω m => by
              change x < -(if ω ∈ E then (1:ℝ) else 0) at m
              split_ifs at m <;> linarith
          rw [this]; simp [h2_zero])
    simpa using this
  have Q1 : V1 Q = 1 := by
    show rho h1 μ Q = 1
    have union : μ.real (A ∪ E) = 2/3 := by
      have := measureReal_union_add_inter (μ := μ) (s := A) hE
      rw [hμA, hμE, hAE] at this; linarith
    have v : ∀ ω, Q ω = (if ω ∈ A then (1:ℝ) else 0) + (if ω ∈ E then 1 else 0) := fun ω => by
      simp only [Q, Xv, Ev]
    have S0 : ∀ x : ℝ, x < 0 → {ω | x < Q ω} = Set.univ := fun x hx => Set.eq_univ_of_forall fun ω => by
      change x < Q ω; rw [v]; split_ifs <;> linarith
    have S1 : ∀ x : ℝ, 0 ≤ x → x < 1 → {ω | x < Q ω} = A ∪ E := fun x a b => by
      ext ω
      change x < Q ω ↔ ω ∈ A ∨ ω ∈ E
      rw [v]
      by_cases m : ω ∈ A <;> by_cases n : ω ∈ E <;> simp [m, n] <;> linarith
    have S2 : ∀ x : ℝ, 1 ≤ x → x < 2 → {ω | x < Q ω} = A ∩ E := fun x a b => by
      ext ω
      change x < Q ω ↔ ω ∈ A ∧ ω ∈ E
      rw [v]
      by_cases m : ω ∈ A <;> by_cases n : ω ∈ E <;> simp [m, n] <;> linarith
    have S3 : ∀ x : ℝ, 2 ≤ x → {ω | x < Q ω} = ∅ := fun x a =>
      eq_empty_of_forall_notMem fun ω (m : x < Q ω) => by
        rw [v] at m; split_ifs at m <;> linarith
    have e : (fun x => h1 (μ.real {ω | x < Q ω})) = (Set.Ico (0:ℝ) 1).indicator (fun _ => 1) := by
      funext x
      rcases lt_or_ge x 0 with a | a
      · rw [S0 x a, Set.indicator_of_notMem (show x ∉ Set.Ico (0:ℝ) 1 from fun m => not_le.2 a m.1)]; simp [h1_one]
      rcases lt_or_ge x 1 with b | b
      · rw [S1 x a b, union, p4, Set.indicator_of_mem (show x ∈ Set.Ico (0:ℝ) 1 from ⟨a, b⟩)]
      rw [Set.indicator_of_notMem (show x ∉ Set.Ico (0:ℝ) 1 from fun m => not_lt.2 b m.2)]
      rcases lt_or_ge x 2 with c | c
      · rw [S2 x b c, hAE, p5]
      · rw [S3 x c]; simp [h1_zero]
    have hi : Integrable (fun x => h1 (μ.real {ω | x < Q ω})) := by
      rw [e]; exact (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))
    rw [rho_eq h1 h1_one μ Q hi, e, integral_indicator_const _ measurableSet_Ico]
    simp [measureReal_def]
  refine ⟨admZ, z1, z2, ?_, ?_⟩
  · intro Y hY a b
    obtain ⟨Ym, K, hK⟩ := hY
    have lb := lower_bound μ A hA hμA Y Ym K hK
    change 2 ≤ V1 Y + 2 * V2 Y ∨ 2 ≤ 2 * V1 Y + V2 Y at lb
    rw [z1] at a ⊢; rw [z2] at b ⊢
    rcases lb with l | l <;> constructor <;> linarith
  · intro l1 l2 a b ne
    have pos : 0 < l1 + l2 := by
      rcases a.lt_or_eq with h | h
      · linarith
      rcases b.lt_or_eq with h' | h'
      · linarith
      exact (ne (by rw [← h, ← h'])).elim
    rcases le_total l1 l2 with h | h
    · refine ⟨Q, admQ, ?_⟩
      rw [Q1, Q2, z1, z2]; linarith
    · refine ⟨fun _ => 0, admP, ?_⟩
      rw [P1, P2, z1, z2]; linarith

/-- The assumptions are satisfiable: Lebesgue measure on `(0,1]`. -/
theorem space_exists :
    ∃ (μ : Measure ℝ) (A E : Set ℝ), IsProbabilityMeasure μ ∧ (∀ x, μ {x} = 0) ∧ MeasurableSet A ∧
      MeasurableSet E ∧ μ.real A = 1/2 ∧ μ.real E = 1/3 ∧ μ.real (A ∩ E) = 1/6 := by
  refine ⟨volume.restrict (Ioc 0 1), Ioc 0 (1/2), Ioc (1/3) (2/3), ⟨by simp⟩, fun x => le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) zero_le,
    measurableSet_Ioc, measurableSet_Ioc, ?_, ?_, ?_⟩
  all_goals
    rw [measureReal_restrict_apply (by measurability)]
    norm_num [Set.Ioc_inter_Ioc, Real.volume_real_Ioc]

end Choquet

#print axioms Choquet.counterexample
