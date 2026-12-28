import Mathlib

/-!
Freixas, Parigi and Rochet, "Systemic Risk, Interbank Relations, and Liquidity Provision by the
Central Bank", Journal of Money, Credit and Banking 32(3), Part 2 (2000), 611-638, Proposition 6
("too big to fail"). WP = UPF Economics Working Paper 440, an open version.

Neither part of Proposition 6 holds as printed. The exact conditions proved here are ours, not the
paper's; a closure at the periphery that causes contagion implies that a closure at the centre does.

Banks: index 0 is the paper's bank 1 (the money centre), indices 1 and 2 are banks 2 and 3.
-/

set_option autoImplicit false
noncomputable section

namespace FPR6

open Finset

/-! ## The depositors' game -/

/- Section 5 / WP section 6: "t12 = t13 = 1/2 and t21 = t31 = 1, t23 = t32 = 0", and
Π = (1-λ) I + λ T (WP (2.1)). π i j: share of location i's depositors who consume at j. -/
def π (L : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 - L, L / 2, L / 2; L, 1 - L, 0; L, 0, 1 - L]

/- A profile: x j = true means that depositors consuming at bank j stay (x^j = 1). -/
abbrev Profile := Fin 3 → Bool

def s (x : Profile) (j : Fin 3) : ℝ := if x j then 1 else 0

/- The withdrawal formula (WP (2.2) and the three formulas of WP section 6):
X_i = max[1 - Σ_j π_ij (1 - x^j) D0/α, 0]. A closed bank k has x^k = 0, so the sum contains
π_ik D0/α: the travellers to k withdraw at t = 1. When everyone at the open banks stays this is
the formula X_i(k) = max[1 - π_ik D0/α, 0] of p.625 (lemma `withdraw_allStay`). -/
def withdraw (α d L : ℝ) (x : Profile) (i : Fin 3) : ℝ :=
  max (1 - (∑ j, π L i j * (1 - s x j)) * d / α) 0

/- WP section 5 prints the second sum of X_i(k) with π_ji instead of π_ij:
X_i(k) = max[1 - π_ik D0/α - Σ_{j≠k} π_ji (1 - x^j) D0/α, 0]. Both agree when all open banks
stay. The main theorems use `withdraw`; example (ii) is also proved with this one. -/
def withdrawWP5 (α d L : ℝ) (k : Fin 3) (x : Profile) (i : Fin 3) : ℝ :=
  max (1 - π L i k * d / α - (∑ j ∈ univ.erase k, π L j i * (1 - s x j)) * d / α) 0

/- Equations (13), p.625:
X_i(k) R_i + Σ_{j≠k} π_ji D_j x^i = [Σ_{j≠k} π_ij x^j + Σ_{j≠k} π_ji x^i] D_i.
`claims` is the bracket on the right, `inter` the sum on the left. (The term j = i occurs on both
sides, as in equation (5); it cancels.) -/
def claims (L : ℝ) (k : Fin 3) (x : Profile) (i : Fin 3) : ℝ :=
  (∑ j ∈ univ.erase k, π L i j * s x j) + (∑ j ∈ univ.erase k, π L j i) * s x i

def inter (L : ℝ) (k : Fin 3) (x : Profile) (D : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (∑ j ∈ univ.erase k, π L j i * D j) * s x i

/- D solves the balance sheets after bank k is closed, with assets X and returns R.
The closed bank has D_k = 0 (WP section 5: "X_k = 0 and D_k = 0").
An open bank on which nobody holds a claim (`claims` = 0) has D_i = v, where v is any value not
above D0 (hypothesis v ≤ D0 in the theorems). Its equation then reads X_i R_i = 0: a bank with no
claims and no assets has an indeterminate D_i, which is set to v (a claim on an empty bank is not
worth more than D0; v = 0 is the natural value, and no result depends on v). A bank with assets
but no claims has no solution. -/
def Balance (v L : ℝ) (R : Fin 3 → ℝ) (k : Fin 3) (X : Fin 3 → ℝ) (x : Profile)
    (D : Fin 3 → ℝ) : Prop :=
  D k = 0 ∧ ∀ i, i ≠ k →
    X i * R i + inter L k x D i = claims L k x i * D i ∧ (claims L k x i = 0 → D i = v)

/- The paper's rule: "x^j = 1 if D_j > D0", and 0 otherwise. -/
def StrictRule (d : ℝ) (k : Fin 3) (x : Profile) (D : Fin 3 → ℝ) : Prop :=
  ∀ i, i ≠ k → (x i = true ↔ d < D i)

/- The tie-neutral rule (Nash): at D_j = D0 a depositor may do either. -/
def WeakRule (d : ℝ) (k : Fin 3) (x : Profile) (D : Fin 3 → ℝ) : Prop :=
  ∀ i, i ≠ k → (x i = true → d ≤ D i) ∧ (x i = false → D i ≤ d)

/- Equilibrium of the depositors' game after the closure of bank k, under the paper's rule
(`Equilibrium`) and under the tie-neutral rule (`EquilibriumW`). The refutations show existence
under `Equilibrium` and exclusion under `EquilibriumW`, so the tie rule cannot matter there. -/
def Equilibrium (v α d R L : ℝ) (k : Fin 3) (x : Profile) : Prop :=
  x k = false ∧
    ∃ D, Balance v L (fun _ => R) k (withdraw α d L x) x D ∧ StrictRule d k x D

def EquilibriumW (v α d R L : ℝ) (k : Fin 3) (x : Profile) : Prop :=
  x k = false ∧
    ∃ D, Balance v L (fun _ => R) k (withdraw α d L x) x D ∧ WeakRule d k x D

lemma weak_of_strict {v α d R L : ℝ} {k : Fin 3} {x : Profile}
    (h : Equilibrium v α d R L k x) : EquilibriumW v α d R L k x := by
  obtain ⟨hk, D, hB, hr⟩ := h
  refine ⟨hk, D, hB, fun i hi => ⟨fun hx => ((hr i hi).1 hx).le, fun hx => ?_⟩⟩
  by_contra hc
  have := (hr i hi).2 (lt_of_not_ge hc)
  simp [hx] at this

/- Everyone at the open banks stays; everyone runs. -/
def allStay (k : Fin 3) : Profile := fun i => decide (i ≠ k)
def allRun : Profile := fun _ => false

/-! ## The printed statements -/

/- The parameter restrictions of the model: 0 < α ≤ 1, D0 > 0, R > D0, 0 < λ < 1. -/
structure Params (α d R L : ℝ) : Prop where
  α_pos : 0 < α
  α_le : α ≤ 1
  d_pos : 0 < d
  dR : d < R
  L_pos : 0 < L
  L_lt : L < 1

/- Proposition 6 (i), p.628: "If L > a(1/D0 - 1/R), the liquidation of bank 1 triggers the
liquidation of all other banks (too-big-to-fail)". Rendered: in every equilibrium after the
closure of bank 1, banks 2 and 3 are both run. -/
def Prop6i : Prop :=
  ∀ α d R L v : ℝ, Params α d R L → v ≤ d → α * (1 / d - 1 / R) < L →
    ∀ x, Equilibrium v α d R L 0 x → x 1 = false ∧ x 2 = false

/- Proposition 6 (ii), p.628: "If L < 2a/D0, liquidation of banks 2 or 3 does not trigger the
liquidation of any of the other two banks." Rendered as in the printed proof: everyone staying at
the two open banks is an equilibrium. -/
def Prop6ii : Prop :=
  ∀ α d R L v : ℝ, Params α d R L → v ≤ d → L < 2 * α / d →
    ∀ k : Fin 3, k ≠ 0 → Equilibrium v α d R L k (allStay k)

/-! ## The balance sheets written out -/

lemma sum_erase3 (f : Fin 3 → ℝ) (k : Fin 3) :
    ∑ j ∈ univ.erase k, f j = f 0 + f 1 + f 2 - f k := by
  rw [sum_erase_eq_sub (mem_univ k), Fin.sum_univ_three]

lemma withdraw_allStay (α d L : ℝ) (k i : Fin 3) (hi : i ≠ k) :
    withdraw α d L (allStay k) i = max (1 - π L i k * d / α) 0 := by
  have _ := hi
  unfold withdraw
  congr 3
  rw [sum_eq_single k]
  · simp [s, allStay]
  · intro j _ hj; simp [s, allStay, hj]
  · simp

lemma withdrawWP5_allStay (α d L : ℝ) (k i : Fin 3) (hi : i ≠ k) :
    withdrawWP5 α d L k (allStay k) i = withdraw α d L (allStay k) i := by
  rw [withdraw_allStay α d L k i hi]
  unfold withdrawWP5
  have : (∑ j ∈ univ.erase k, π L j i * (1 - s (allStay k) j)) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    simp [s, allStay, (mem_erase.1 hj).1]
  rw [this]
  simp

/- Bank 1 closed, all stay: banks 2 and 3 each have assets X and claims 1 - L. -/
lemma balance_centre (v α d L : ℝ) (R : ℝ) (hL : L < 1) (D : Fin 3 → ℝ) :
    Balance v L (fun _ => R) 0 (withdraw α d L (allStay 0)) (allStay 0) D ↔
      D 0 = 0 ∧ (1 - L) * D 1 = max (1 - L * d / α) 0 * R ∧
        (1 - L) * D 2 = max (1 - L * d / α) 0 * R := by
  have hL' : 1 - L ≠ 0 := by intro h; linarith
  have w1 : withdraw α d L (allStay 0) 1 = max (1 - L * d / α) 0 := by
    rw [withdraw_allStay _ _ _ _ _ (by decide)]; simp [π]
  have w2 : withdraw α d L (allStay 0) 2 = max (1 - L * d / α) 0 := by
    rw [withdraw_allStay _ _ _ _ _ (by decide)]; simp [π]
  have c1 : claims L 0 (allStay 0) 1 = (1 - L) + (1 - L) := by
    (simp only [claims, sum_erase3]; simp [π, s, allStay])
  have c2 : claims L 0 (allStay 0) 2 = (1 - L) + (1 - L) := by
    (simp only [claims, sum_erase3]; simp [π, s, allStay])
  have i1 : inter L 0 (allStay 0) D 1 = (1 - L) * D 1 := by
    (simp only [inter, sum_erase3]; simp [π, s, allStay])
  have i2 : inter L 0 (allStay 0) D 2 = (1 - L) * D 2 := by
    (simp only [inter, sum_erase3]; simp [π, s, allStay])
  have c0 : (1 - L) + (1 - L) ≠ 0 := by intro h; apply hL'; linarith
  unfold Balance
  constructor
  · rintro ⟨h0, h⟩
    have e1 := (h 1 (by decide)).1
    have e2 := (h 2 (by decide)).1
    rw [w1, c1, i1] at e1
    rw [w2, c2, i2] at e2
    exact ⟨h0, by linarith, by linarith⟩
  · rintro ⟨h0, e1, e2⟩
    refine ⟨h0, fun i hi => ?_⟩
    fin_cases i
    · exact absurd rfl hi
    · refine ⟨?_, fun h => absurd (c1 ▸ h) c0⟩
      change withdraw α d L (allStay 0) 1 * R + inter L 0 (allStay 0) D 1 = claims L 0 (allStay 0) 1 * D 1
      rw [w1, c1, i1]; linarith
    · refine ⟨?_, fun h => absurd (c2 ▸ h) c0⟩
      change withdraw α d L (allStay 0) 2 * R + inter L 0 (allStay 0) D 2 = claims L 0 (allStay 0) 2 * D 2
      rw [w2, c2, i2]; linarith

/- The other peripheral bank. -/
def other (k : Fin 3) : Fin 3 := if k = 1 then 2 else 1

/- Bank k ∈ {2, 3} closed, all stay, h = L/2:
(1+h) D1 = X1 R + L Dm and (1+h) Dm = R + h D1, where m is the other peripheral bank.
This is equation (21) with the coefficient 1 + L/2 on D1. -/
lemma balance_periphery (v α d L R : ℝ) (_hα : 0 < α) (_hd : 0 < d) (hL0 : 0 < L) (hL : L < 1)
    (k : Fin 3) (hk : k ≠ 0) (D : Fin 3 → ℝ) :
    Balance v L (fun _ => R) k (withdraw α d L (allStay k)) (allStay k) D ↔
      D k = 0 ∧ (1 + L / 2) * D 0 = max (1 - L / 2 * d / α) 0 * R + L * D (other k) ∧
        (1 + L / 2) * D (other k) = R + L / 2 * D 0 := by
  have hk' : k = 1 ∨ k = 2 := by omega
  have hm0 : other k ≠ 0 := by rcases hk' with rfl | rfl <;> decide
  have hmk : other k ≠ k := by rcases hk' with rfl | rfl <;> decide
  have w0 : withdraw α d L (allStay k) 0 = max (1 - L / 2 * d / α) 0 := by
    rw [withdraw_allStay _ _ _ _ _ hk.symm]
    rcases hk' with rfl | rfl <;> simp [π]
  have wm : withdraw α d L (allStay k) (other k) = 1 := by
    rw [withdraw_allStay _ _ _ _ _ hmk]
    rcases hk' with rfl | rfl <;> simp [π, other]
  have c0 : claims L k (allStay k) 0 = (1 - L + L / 2) + (1 - L + L) := by
    rcases hk' with rfl | rfl <;> simp only [claims, sum_erase3] <;> simp [π, s, allStay]
  have cm : claims L k (allStay k) (other k) = 1 + (1 - L + L / 2) := by
    rcases hk' with rfl | rfl <;> simp only [claims, sum_erase3] <;> simp [π, s, allStay, other] <;> ring
  have i0 : inter L k (allStay k) D 0 = (1 - L) * D 0 + L * D (other k) := by
    rcases hk' with rfl | rfl <;> (simp only [inter, sum_erase3]; simp [π, s, allStay, other]; try ring)
  have im : inter L k (allStay k) D (other k) = L / 2 * D 0 + (1 - L) * D (other k) := by
    rcases hk' with rfl | rfl <;> simp only [inter, sum_erase3] <;> simp [π, s, allStay, other]
  have n0 : (1 - L + L / 2) + (1 - L + L) ≠ 0 := by intro h; linarith
  have nm : 1 + (1 - L + L / 2) ≠ 0 := by intro h; linarith
  unfold Balance
  constructor
  · rintro ⟨h0, h⟩
    have e0 := (h 0 hk.symm).1
    have em := (h (other k) hmk).1
    rw [w0, c0, i0] at e0
    rw [wm, cm, im] at em
    exact ⟨h0, by linarith, by linarith⟩
  · rintro ⟨h0, e0, em⟩
    refine ⟨h0, fun i hi => ?_⟩
    have : i = 0 ∨ i = other k := by
      rcases hk' with rfl | rfl <;> fin_cases i <;> simp [other] at hi ⊢
    rcases this with rfl | rfl
    · refine ⟨?_, fun h => absurd (c0 ▸ h) n0⟩
      rw [w0, c0, i0]; linarith
    · refine ⟨?_, fun h => absurd (cm ▸ h) nm⟩
      rw [wm, cm, im]; linarith

/- Explicit solutions. -/
def Dc (α d R L : ℝ) : Fin 3 → ℝ :=
  ![0, max (1 - L * d / α) 0 * R / (1 - L), max (1 - L * d / α) 0 * R / (1 - L)]

def det (L : ℝ) : ℝ := 1 + 2 * (L / 2) - (L / 2) ^ 2
def D1p (α d R L : ℝ) : ℝ :=
  R * (max (1 - L / 2 * d / α) 0 * (1 + L / 2) + 2 * (L / 2)) / det L
def Dmp (α d R L : ℝ) : ℝ :=
  R * ((1 + L / 2) + L / 2 * max (1 - L / 2 * d / α) 0) / det L
def Dp (α d R L : ℝ) (k : Fin 3) : Fin 3 → ℝ :=
  fun i => if i = 0 then D1p α d R L else if i = k then 0 else Dmp α d R L

lemma det_pos {L : ℝ} (h0 : 0 < L) (h1 : L < 1) : 0 < det L := by
  unfold det; nlinarith

lemma balance_centre_iff (v α d R L : ℝ) (hL : L < 1) (D : Fin 3 → ℝ) :
    Balance v L (fun _ => R) 0 (withdraw α d L (allStay 0)) (allStay 0) D ↔ D = Dc α d R L := by
  have hL' : 1 - L ≠ 0 := by intro h; linarith
  rw [balance_centre v α d L R hL]
  constructor
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i
    · simpa [Dc] using h0
    · change D 1 = max (1 - L * d / α) 0 * R / (1 - L)
      rw [eq_div_iff hL', mul_comm]; exact h1
    · change D 2 = max (1 - L * d / α) 0 * R / (1 - L)
      rw [eq_div_iff hL', mul_comm]; exact h2
  · rintro rfl
    refine ⟨rfl, ?_, ?_⟩ <;> simp [Dc] <;> field_simp

lemma balance_periphery_iff (v α d R L : ℝ) (hα : 0 < α) (hd : 0 < d) (hL0 : 0 < L) (hL : L < 1)
    (k : Fin 3) (hk : k ≠ 0) (D : Fin 3 → ℝ) :
    Balance v L (fun _ => R) k (withdraw α d L (allStay k)) (allStay k) D ↔
      D = Dp α d R L k := by
  have hk' : k = 1 ∨ k = 2 := by omega
  have hm0 : other k ≠ 0 := by rcases hk' with rfl | rfl <;> decide
  have hmk : other k ≠ k := by rcases hk' with rfl | rfl <;> decide
  have hdet := (det_pos hL0 hL).ne'
  rw [balance_periphery v α d L R hα hd hL0 hL k hk]
  have v0 : Dp α d R L k 0 = D1p α d R L := by simp [Dp]
  have vk : Dp α d R L k k = 0 := by simp [Dp, hk]
  have vm : Dp α d R L k (other k) = Dmp α d R L := by simp [Dp, hm0, hmk]
  set X := max (1 - L / 2 * d / α) 0 with hX
  have s1 : (1 + L / 2) * D1p α d R L = X * R + L * Dmp α d R L := by
    unfold D1p Dmp; rw [← hX]; field_simp; unfold det; ring
  have s2 : (1 + L / 2) * Dmp α d R L = R + L / 2 * D1p α d R L := by
    unfold D1p Dmp; rw [← hX]; field_simp; unfold det; ring
  constructor
  · rintro ⟨h0, h1, h2⟩
    have a : det L * D 0 = det L * D1p α d R L := by
      unfold det
      linear_combination (1 + L / 2) * h1 + L * h2 - (1 + L / 2) * s1 - L * s2
    have e0 : D 0 = D1p α d R L := mul_left_cancel₀ hdet a
    have em : D (other k) = Dmp α d R L := by
      have : (1 + L / 2) * D (other k) = (1 + L / 2) * Dmp α d R L := by
        rw [h2, s2, e0]
      exact mul_left_cancel₀ (by positivity) this
    funext i
    have : i = 0 ∨ i = k ∨ i = other k := by
      rcases hk' with rfl | rfl <;> fin_cases i <;> simp [other]
    rcases this with rfl | rfl | rfl
    · rw [v0, e0]
    · rw [vk, h0]
    · rw [vm, em]
  · rintro rfl
    rw [v0, vk, vm]
    exact ⟨rfl, s1, s2⟩

/- The balance sheets of the all-stay profile have exactly one solution. -/
theorem unique_centre (v α d R L : ℝ) (hL : L < 1) :
    ∃! D, Balance v L (fun _ => R) 0 (withdraw α d L (allStay 0)) (allStay 0) D :=
  ⟨_, (balance_centre_iff v α d R L hL _).2 rfl, fun _ h => (balance_centre_iff v α d R L hL _).1 h⟩

theorem unique_periphery (v α d R L : ℝ) (hα : 0 < α) (hd : 0 < d) (hL0 : 0 < L) (hL : L < 1)
    (k : Fin 3) (hk : k ≠ 0) :
    ∃! D, Balance v L (fun _ => R) k (withdraw α d L (allStay k)) (allStay k) D :=
  ⟨_, (balance_periphery_iff v α d R L hα hd hL0 hL k hk _).2 rfl,
    fun _ h => (balance_periphery_iff v α d R L hα hd hL0 hL k hk _).1 h⟩

lemma allStay_self (k : Fin 3) : allStay k k = false := by simp [allStay]
lemma allStay_ne {k i : Fin 3} (h : i ≠ k) : allStay k i = true := by simp [allStay, h]

/- All stay is an equilibrium iff the unique solution is above D0 (weakly / strictly). -/
lemma eqW_centre (v α d R L : ℝ) (hL : L < 1) :
    EquilibriumW v α d R L 0 (allStay 0) ↔ d ≤ Dc α d R L 1 := by
  constructor
  · rintro ⟨-, D, hB, hr⟩
    rw [balance_centre_iff v α d R L hL] at hB
    exact hB ▸ (hr 1 (by decide)).1 (allStay_ne (by decide))
  · intro h
    refine ⟨allStay_self 0, _, (balance_centre_iff v α d R L hL _).2 rfl, fun i hi => ?_⟩
    refine ⟨fun _ => ?_, fun hx => by simp [allStay_ne hi] at hx⟩
    fin_cases i
    · exact absurd rfl hi
    · exact h
    · exact h

lemma eq_centre (v α d R L : ℝ) (hL : L < 1) :
    Equilibrium v α d R L 0 (allStay 0) ↔ d < Dc α d R L 1 := by
  constructor
  · rintro ⟨-, D, hB, hr⟩
    rw [balance_centre_iff v α d R L hL] at hB
    exact hB ▸ (hr 1 (by decide)).1 (allStay_ne (by decide))
  · intro h
    refine ⟨allStay_self 0, _, (balance_centre_iff v α d R L hL _).2 rfl, fun i hi => ?_⟩
    refine ⟨fun _ => ?_, fun _ => allStay_ne hi⟩
    fin_cases i
    · exact absurd rfl hi
    · exact h
    · exact h

/-! ## (1) Part (i) as printed does not hold -/

/- α = 1/2, D0 = 1, R = 2, λ = 3/10: the printed threshold is 1/4 < 3/10, the balance sheets have
exactly one solution, D2 = D3 = 8/7 > D0, and everyone staying at banks 2 and 3 is an
equilibrium. -/
theorem example_i (v : ℝ) :
    Params (1/2) 1 2 (3/10) ∧ (1/2 : ℝ) * (1 / 1 - 1 / 2) < 3/10 ∧
    (∃! D, Balance v (3/10) (fun _ => 2) 0 (withdraw (1/2) 1 (3/10) (allStay 0)) (allStay 0) D) ∧
    (∀ D, Balance v (3/10) (fun _ => 2) 0 (withdraw (1/2) 1 (3/10) (allStay 0)) (allStay 0) D →
      D 1 = 8/7 ∧ D 2 = 8/7) ∧
    Equilibrium v (1/2) 1 2 (3/10) 0 (allStay 0) := by
  have h87 : Dc (1/2) 1 2 (3/10) 1 = 8/7 ∧ Dc (1/2) 1 2 (3/10) 2 = 8/7 := by
    constructor <;> simp [Dc] <;> norm_num
  refine ⟨by constructor <;> norm_num, by norm_num, unique_centre _ _ _ _ _ (by norm_num),
    fun D h => ?_, ?_⟩
  · rw [balance_centre_iff _ _ _ _ _ (by norm_num)] at h
    rw [h]; exact h87
  · rw [eq_centre _ _ _ _ _ (by norm_num), h87.1]; norm_num

theorem prop6i_false : ¬ Prop6i := by
  intro h
  obtain ⟨hp, ht, -, -, he⟩ := example_i 0
  have := (h _ _ _ _ 0 hp zero_le_one ht _ he).1
  simp [allStay] at this

/-! ## (2) Part (ii) as printed does not hold -/

lemma profile_cases (k : Fin 3) (hk : k ≠ 0) (x : Profile) (hx : x k = false) :
    x = allRun ∨ x = allStay k ∨ (x 0 = true ∧ x (other k) = false) ∨
      (x 0 = false ∧ x (other k) = true) := by
  have hk' : k = 1 ∨ k = 2 := by omega
  cases h0 : x 0 <;> cases hm : x (other k)
  · left; funext i
    rcases hk' with rfl | rfl <;> fin_cases i <;> simp_all [allRun, other]
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · right; left; funext i
    rcases hk' with rfl | rfl <;> fin_cases i <;> simp_all [allStay, other]

/- The full run is an equilibrium whenever D0 ≥ α (under either tie rule, since v ≤ D0). -/
lemma full_run (v α d R L : ℝ) (hα : 0 < α) (hd : α ≤ d) (hv : v ≤ d) (k : Fin 3) :
    Equilibrium v α d R L k allRun := by
  have hX : ∀ i, withdraw α d L allRun i = 0 := by
    intro i
    have : ∑ j, π L i j * (1 - s allRun j) = 1 := by
      fin_cases i <;> (simp [s, allRun, Fin.sum_univ_three, π]; try ring)
    rw [withdraw, this, one_mul]
    exact max_eq_right (sub_nonpos.2 ((one_le_div hα).2 hd))
  refine ⟨rfl, fun i => if i = k then 0 else v, ⟨by simp, fun i hi => ?_⟩, fun i hi => ?_⟩
  · have c : claims L k allRun i = 0 := by simp [claims, s, allRun]
    have n : inter L k allRun (fun i => if i = k then 0 else v) i = 0 := by simp [inter, s, allRun]
    refine ⟨by rw [hX, c, n]; ring, fun _ => by simp [hi]⟩
  · simp [allRun, hi, hv]

/- With α = 1/2, D0 = 1, R = 21/20, λ = 1/2, and either form of the withdrawal formula: no
profile other than the full run satisfies the balance sheets and the weak rule. -/
lemma only_run (v : ℝ) (k : Fin 3) (hk : k ≠ 0) (X : Profile → Fin 3 → ℝ)
    (hX : X = withdraw (1/2) 1 (1/2) ∨ X = withdrawWP5 (1/2) 1 (1/2) k)
    (x : Profile) (hxk : x k = false) (D : Fin 3 → ℝ)
    (hB : Balance v (1/2) (fun _ => 21/20) k (X x) x D) (hr : WeakRule 1 k x D) :
    x = allRun := by
  have hk' : k = 1 ∨ k = 2 := by omega
  have hmk : other k ≠ k := by rcases hk' with rfl | rfl <;> decide
  rcases profile_cases k hk x hxk with h | h | ⟨h0, hm⟩ | ⟨h0, hm⟩
  · exact h
  · -- all stay: D1 = 189/230 < D0
    exfalso
    subst h
    have hW : Balance v (1/2) (fun _ => 21/20) k (withdraw (1/2) 1 (1/2) (allStay k))
        (allStay k) D := by
      rcases hX with rfl | rfl
      · exact hB
      · refine ⟨hB.1, fun i hi => ?_⟩
        rw [← withdrawWP5_allStay _ _ _ _ _ hi]; exact hB.2 i hi
    rw [balance_periphery_iff v (1/2) 1 (21/20) (1/2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) k hk] at hW
    have h1 := (hr 0 hk.symm).1 (allStay_ne hk.symm)
    rw [hW] at h1
    simp [Dp, D1p, det] at h1
    norm_num at h1
  · -- the centre stays, the other peripheral bank runs: D1 = 0
    exfalso
    have h1 := (hr 0 hk.symm).1 h0
    have e0 := (hB.2 0 hk.symm).1
    have em := (hB.2 (other k) hmk).1
    have x1 : X x 0 = 0 ∧ X x (other k) = 0 := by
      rcases hX with rfl | rfl <;> rcases hk' with rfl | rfl <;> simp [other] at hm <;>
        simp only [withdraw, withdrawWP5, sum_erase3, Fin.sum_univ_three] <;>
        simp [π, s, other, h0, hm, hxk] <;>
        norm_num
    rw [x1.1] at e0
    rw [x1.2] at em
    rcases hk' with rfl | rfl <;> simp [other] at hm em <;>
      simp only [claims, inter, sum_erase3] at e0 em <;>
      simp [π, s, h0, hm, hxk] at e0 em <;>
      norm_num at e0 em <;> linarith
  · -- the other peripheral bank stays, the centre runs: it gets less than D0
    exfalso
    have h1 := (hr (other k) hmk).1 hm
    have e0 := (hB.2 0 hk.symm).1
    have em := (hB.2 (other k) hmk).1
    have x0 : X x 0 = 0 := by
      rcases hX with rfl | rfl <;> rcases hk' with rfl | rfl <;> simp [other] at hm <;>
        simp only [withdraw, withdrawWP5, sum_erase3, Fin.sum_univ_three] <;>
        simp [π, s, h0, hm, hxk] <;>
        norm_num
    have xm : X x (other k) ≤ 1/2 := by
      rcases hX with rfl | rfl <;> rcases hk' with rfl | rfl <;> simp [other] at hm <;>
        simp only [withdraw, withdrawWP5, sum_erase3, Fin.sum_univ_three] <;>
        simp [π, s, other, h0, hm, hxk] <;>
        norm_num
    rw [x0] at e0
    rcases hk' with rfl | rfl <;> simp [other] at hm em h1 xm <;>
      simp only [claims, inter, sum_erase3] at e0 em <;>
      simp [π, s, h0, hm, hxk] at e0 em <;>
      norm_num at e0 em <;> linarith

/- α = 1/2, D0 = 1, R = 21/20, λ = 1/2 (below the printed bound 2α/D0 = 1), bank k ∈ {2,3} closed:
in the all-stay balance sheets D1 = 189/230 < D0 and the other peripheral bank has 231/230; the
full run is an equilibrium (paper's rule) and is the only one (even under the tie-neutral rule). -/
theorem example_ii (v : ℝ) (hv : v ≤ 1) (k : Fin 3) (hk : k ≠ 0) :
    Params (1/2) 1 (21/20) (1/2) ∧ (1/2 : ℝ) < 2 * (1/2) / 1 ∧
    (∀ D, Balance v (1/2) (fun _ => 21/20) k (withdraw (1/2) 1 (1/2) (allStay k)) (allStay k) D →
      D 0 = 189/230 ∧ D (other k) = 231/230) ∧
    Equilibrium v (1/2) 1 (21/20) (1/2) k allRun ∧
    (∀ x, EquilibriumW v (1/2) 1 (21/20) (1/2) k x ↔ x = allRun) ∧
    (∀ x, Equilibrium v (1/2) 1 (21/20) (1/2) k x ↔ x = allRun) := by
  have run := full_run v (1/2) 1 (21/20) (1/2) (by norm_num) (by norm_num) hv k
  have only : ∀ x, EquilibriumW v (1/2) 1 (21/20) (1/2) k x → x = allRun := by
    rintro x ⟨hxk, D, hB, hr⟩
    exact only_run v k hk _ (Or.inl rfl) x hxk D hB hr
  refine ⟨by constructor <;> norm_num, by norm_num, fun D h => ?_, run,
    fun x => ⟨only x, fun h => h ▸ weak_of_strict run⟩,
    fun x => ⟨fun h => only x (weak_of_strict h), fun h => h ▸ run⟩⟩
  rw [balance_periphery_iff v (1/2) 1 (21/20) (1/2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) k hk] at h
  have hk' : k = 1 ∨ k = 2 := by omega
  rw [h]
  rcases hk' with rfl | rfl <;> constructor <;> simp [Dp, D1p, Dmp, det, other] <;> norm_num

/- The same with the other form of the withdrawal formula (WP section 5). -/
theorem example_ii_WP5 (v : ℝ) (k : Fin 3) (hk : k ≠ 0) (x : Profile) (hxk : x k = false)
    (D : Fin 3 → ℝ)
    (hB : Balance v (1/2) (fun _ => 21/20) k (withdrawWP5 (1/2) 1 (1/2) k x) x D)
    (hr : WeakRule 1 k x D) : x = allRun :=
  only_run v k hk _ (Or.inr rfl) x hxk D hB hr

theorem prop6ii_false : ¬ Prop6ii := by
  intro h
  obtain ⟨hp, ht, -, -, -, honly⟩ := example_ii 0 zero_le_one 1 (by decide)
  have := (honly _).1 (h _ _ _ _ 0 hp zero_le_one ht 1 (by decide))
  have := congrFun this 0
  simp [allStay, allRun] at this

/-! ## (3) The exact repairs -/

/- The inequality behind (i), in the form that needs no sign condition on R - α. -/
lemma centre_le {α d R L : ℝ} (p : Params α d R L) :
    d ≤ Dc α d R L 1 ↔ L * d * (R - α) ≤ α * (R - d) := by
  obtain ⟨hα, -, hd, hdR, hL0, hL⟩ := p
  have h1 : 0 < 1 - L := by linarith
  have e : Dc α d R L 1 = max (1 - L * d / α) 0 * R / (1 - L) := rfl
  rw [e, le_div_iff₀ h1]
  have hR : 0 < R := hd.trans hdR
  have key : (1 - L * d / α) * R - d * (1 - L) = (α * (R - d) - L * d * (R - α)) / α := by
    field_simp; ring
  rcases le_total 0 (1 - L * d / α) with h | h
  · rw [max_eq_left h]
    constructor
    · intro hh
      have : 0 ≤ (α * (R - d) - L * d * (R - α)) / α := by rw [← key]; linarith
      have := (div_nonneg_iff.1 this)
      rcases this with ⟨a, -⟩ | ⟨-, b⟩
      · linarith
      · linarith
    · intro hh
      have : 0 ≤ (α * (R - d) - L * d * (R - α)) / α := div_nonneg (by linarith) hα.le
      rw [← key] at this; linarith
  · rw [max_eq_right h, zero_mul]
    have hq : α ≤ L * d := by
      have : 1 ≤ L * d / α := by linarith
      exact (one_le_div hα).1 this
    constructor
    · intro hh; nlinarith
    · intro hh
      exfalso
      -- with α ≤ L d, the right-hand condition cannot hold
      nlinarith [mul_le_mul_of_nonneg_right hq (sub_nonneg.2 hdR.le), mul_pos hα hd,
        mul_pos (mul_pos hα hd) h1]

lemma centre_lt {α d R L : ℝ} (p : Params α d R L) :
    d < Dc α d R L 1 ↔ L * d * (R - α) < α * (R - d) := by
  have p' := p
  obtain ⟨hα, -, hd, hdR, hL0, hL⟩ := p'
  have h1 : 0 < 1 - L := by linarith
  have e : Dc α d R L 1 = max (1 - L * d / α) 0 * R / (1 - L) := rfl
  have key : (1 - L * d / α) * R - d * (1 - L) = (α * (R - d) - L * d * (R - α)) / α := by
    field_simp; ring
  constructor
  · intro h
    have hle := (centre_le p).1 h.le
    refine lt_of_le_of_ne hle fun heq => ?_
    rw [heq, sub_self, zero_div] at key
    have hX : 0 ≤ 1 - L * d / α := by
      have hR : 0 < R := hd.trans hdR
      have : (1 - L * d / α) * R = d * (1 - L) := by linarith
      exact nonneg_of_mul_nonneg_left (this ▸ (mul_pos hd h1).le) hR
    rw [e, max_eq_left hX, lt_div_iff₀ h1] at h
    linarith
  · intro h
    have hle := (centre_le p).2 h.le
    refine lt_of_le_of_ne hle fun heq => ?_
    rw [e, eq_div_iff h1.ne'] at heq
    have hX : 1 - L * d / α = max (1 - L * d / α) 0 := by
      refine (max_eq_left ?_).symm
      by_contra hc
      rw [max_eq_right (le_of_not_ge hc), zero_mul] at heq
      exact (mul_pos hd h1).ne' heq
    rw [← hX] at heq
    have : (α * (R - d) - L * d * (R - α)) / α = 0 := by rw [← key, ← heq]; ring
    rcases div_eq_zero_iff.1 this with h0 | h0
    · linarith
    · exact hα.ne' h0

/- Repair of (i), tie-neutral rule: contagion (everyone staying is not an equilibrium) iff
α (R - D0) < λ D0 (R - α). -/
theorem repair_i {α d R L v : ℝ} (p : Params α d R L) :
    ¬ EquilibriumW v α d R L 0 (allStay 0) ↔ α * (R - d) < L * d * (R - α) := by
  rw [eqW_centre v α d R L p.L_lt, centre_le p, not_le]

/- Under the paper's rule (stay only if D > D0) the boundary case is contagion too. -/
theorem repair_i_strict {α d R L v : ℝ} (p : Params α d R L) :
    ¬ Equilibrium v α d R L 0 (allStay 0) ↔ α * (R - d) ≤ L * d * (R - α) := by
  rw [eq_centre v α d R L p.L_lt, centre_lt p, not_lt]

/- In the form of a threshold on λ; this needs R > α (automatic if D0 ≥ α). -/
theorem repair_i_threshold {α d R L v : ℝ} (p : Params α d R L) (hRα : α < R) :
    ¬ EquilibriumW v α d R L 0 (allStay 0) ↔ α * (R - d) / (d * (R - α)) < L := by
  have : 0 < d * (R - α) := mul_pos p.d_pos (by linarith)
  rw [repair_i p, div_lt_iff₀ this, mul_assoc]

/- The repaired statement as printed: under the condition, and only under it, every equilibrium
has both peripheral banks run. -/
theorem repair_i_every {α d R L v : ℝ} (p : Params α d R L) :
    (∀ x, EquilibriumW v α d R L 0 x → x 1 = false ∧ x 2 = false) ↔
      α * (R - d) < L * d * (R - α) := by
  constructor
  · intro h
    rw [← repair_i (v := v) p]
    intro he
    have := (h _ he).1
    simp [allStay] at this
  · rintro hc x ⟨h0, D, hB, hr⟩
    -- a staying peripheral bank has the same balance sheet as in the all-stay profile
    have stay : ∀ i : Fin 3, i = 1 ∨ i = 2 → x i = true → False := by
      intro i hi hx
      have hi0 : i ≠ 0 := by rcases hi with rfl | rfl <;> decide
      have h1 := (hr i hi0).1 hx
      have e := (hB.2 i hi0).1
      have hw : withdraw α d L x i = max (1 - L * d / α) 0 := by
        unfold withdraw
        congr 3
        rcases hi with rfl | rfl <;> simp [Fin.sum_univ_three, π, s, h0, hx]
      have hc' : claims L 0 x i = (1 - L) + (1 - L) := by
        rcases hi with rfl | rfl <;> simp only [claims, sum_erase3] <;> simp [π, s, h0, hx]
      have hn : inter L 0 x D i = (1 - L) * D i := by
        rcases hi with rfl | rfl <;> simp only [inter, sum_erase3] <;> simp [π, s, hx]
      rw [hw, hc', hn] at e
      have h2 : 0 < 1 - L := by have := p.L_lt; linarith
      have : d ≤ Dc α d R L 1 := by
        change d ≤ max (1 - L * d / α) 0 * R / (1 - L)
        rw [le_div_iff₀ h2]
        have := mul_le_mul_of_nonneg_right h1 h2.le
        nlinarith
      rw [centre_le p] at this
      linarith
    constructor
    · cases h : x 1
      · rfl
      · exact (stay 1 (Or.inl rfl) h).elim
    · cases h : x 2
      · rfl
      · exact (stay 2 (Or.inr rfl) h).elim

/- "No contagion" after closing a peripheral bank: everyone staying is an equilibrium, and no open
bank has to liquidate all its assets. -/
def NoContagionPeriphery (v α d R L : ℝ) (k : Fin 3) : Prop :=
  EquilibriumW v α d R L k (allStay k) ∧ ∀ i, i ≠ k → 0 < withdraw α d L (allStay k) i

/- The condition of the repair of (ii), h = λ/2:
1 + 3h - h(1+h) D0/α ≥ (D0/R)(1 + 2h - h²). -/
def CondII (α d R L : ℝ) : Prop :=
  d / R * (1 + 2 * (L / 2) - (L / 2) ^ 2) ≤
    1 + 3 * (L / 2) - L / 2 * (1 + L / 2) * (d / α)

lemma condII_iff {α d R L : ℝ} (p : Params α d R L) (hq : L * d / α < 2) :
    d ≤ D1p α d R L ↔ CondII α d R L := by
  have hR : 0 < R := p.d_pos.trans p.dR
  have hdet := det_pos p.L_pos p.L_lt
  have hX : max (1 - L / 2 * d / α) 0 = 1 - L / 2 * d / α := by
    refine max_eq_left ?_
    have : L / 2 * d / α = L * d / α / 2 := by ring
    linarith
  have e : 1 + 3 * (L / 2) - L / 2 * (1 + L / 2) * (d / α) =
      (1 - L / 2 * d / α) * (1 + L / 2) + 2 * (L / 2) := by ring
  unfold D1p CondII
  rw [hX, e, le_div_iff₀ hdet, div_mul_eq_mul_div d R, div_le_iff₀ hR, det, mul_comm R]

/- If the centre stays weakly (D1 ≥ D0), so does the other peripheral bank. -/
lemma Dmp_ge {α d R L : ℝ} (p : Params α d R L) (h : d ≤ D1p α d R L) : d ≤ Dmp α d R L := by
  have hdet := (det_pos p.L_pos p.L_lt).ne'
  have s2 : (1 + L / 2) * Dmp α d R L = R + L / 2 * D1p α d R L := by
    unfold D1p Dmp; field_simp; unfold det; ring
  have h0 : 0 < 1 + L / 2 := by have := p.L_pos; linarith
  refine le_of_mul_le_mul_left ?_ h0
  rw [s2]
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ L / 2 by have := p.L_pos; linarith)
  have := p.dR
  linarith

lemma eqW_periphery {α d R L v : ℝ} (p : Params α d R L) (k : Fin 3) (hk : k ≠ 0) :
    EquilibriumW v α d R L k (allStay k) ↔ d ≤ D1p α d R L := by
  have bal := balance_periphery_iff v α d R L p.α_pos p.d_pos p.L_pos p.L_lt k hk
  constructor
  · rintro ⟨-, D, hB, hr⟩
    rw [bal] at hB
    have := (hr 0 hk.symm).1 (allStay_ne hk.symm)
    simpa [hB, Dp] using this
  · intro h
    refine ⟨allStay_self k, _, (bal _).2 rfl, fun i hi => ?_⟩
    refine ⟨fun _ => ?_, fun hx => by simp [allStay_ne hi] at hx⟩
    unfold Dp
    split_ifs
    · exact h
    · exact Dmp_ge p h

lemma assets_pos {α d R L : ℝ} (_p : Params α d R L) (k : Fin 3) (hk : k ≠ 0) :
    (∀ i, i ≠ k → 0 < withdraw α d L (allStay k) i) ↔ L * d / α < 2 := by
  have hk' : k = 1 ∨ k = 2 := by omega
  have w0 : withdraw α d L (allStay k) 0 = max (1 - L / 2 * d / α) 0 := by
    rw [withdraw_allStay _ _ _ _ _ hk.symm]
    rcases hk' with rfl | rfl <;> simp [π]
  have e : L / 2 * d / α = L * d / α / 2 := by ring
  constructor
  · intro h
    have := h 0 hk.symm
    rw [w0, lt_max_iff] at this
    rcases this with h | h
    · linarith
    · exact absurd h (lt_irrefl 0)
  · intro h i hi
    rw [withdraw_allStay _ _ _ _ _ hi]
    refine lt_max_of_lt_left ?_
    have h1 : π L i k * d / α < 1 := by
      have : i = 0 ∨ π L i k = 0 := by
        rcases hk' with rfl | rfl <;> fin_cases i <;> simp [π] at hi ⊢
      rcases this with rfl | h0
      · have : π L 0 k * d / α = L * d / α / 2 := by
          rcases hk' with rfl | rfl <;> simp [π] <;> ring
        linarith
      · simp [h0]
    linarith

/- Repair of (ii): no contagion iff λ D0/α < 2 and the condition. -/
theorem repair_ii {α d R L v : ℝ} (p : Params α d R L) (k : Fin 3) (hk : k ≠ 0) :
    NoContagionPeriphery v α d R L k ↔ L * d / α < 2 ∧ CondII α d R L := by
  unfold NoContagionPeriphery
  rw [eqW_periphery p k hk, assets_pos p k hk]
  constructor
  · rintro ⟨h, hq⟩; exact ⟨hq, (condII_iff p hq).1 h⟩
  · rintro ⟨hq, h⟩; exact ⟨(condII_iff p hq).2 h, hq⟩

/- The domain λ D0/α < 2 cannot be dropped: α = 1/10, D0 = 3/10, R = 21/20, λ = 27/40 satisfies
the inequality and everyone staying is an equilibrium, but bank 1 has no assets left. -/
theorem domain_needed :
    Params (1/10) (3/10) (21/20) (27/40) ∧ CondII (1/10) (3/10) (21/20) (27/40) ∧
    ¬ ((27/40 : ℝ) * (3/10) / (1/10) < 2) ∧
    Equilibrium 0 (1/10) (3/10) (21/20) (27/40) 1 (allStay 1) ∧
    withdraw (1/10) (3/10) (27/40) (allStay 1) 0 = 0 := by
  have p : Params (1/10) (3/10) (21/20) (27/40) := by constructor <;> norm_num
  refine ⟨p, by unfold CondII; norm_num, by norm_num,
    ⟨allStay_self 1, _, (balance_periphery_iff 0 _ _ _ _ p.α_pos p.d_pos p.L_pos p.L_lt 1
      (by decide) _).2 rfl, fun i hi => ?_⟩, ?_⟩
  · refine ⟨fun _ => ?_, fun _ => allStay_ne hi⟩
    fin_cases i
    · simp [Dp, D1p, det]; norm_num
    · exact absurd rfl hi
    · simp [Dp, Dmp, det]; norm_num
  · rw [withdraw_allStay _ _ _ _ _ (by decide)]
    simp [π]; norm_num

/-! ## A harmful peripheral closure implies a harmful central one -/

/- Stated contrapositively: if after closing bank 1 everyone staying is an equilibrium, then after
closing bank 2 or bank 3 there is no contagion. -/
theorem central_harmless_imp_peripheral_harmless {α d R L v : ℝ} (p : Params α d R L)
    (h : EquilibriumW v α d R L 0 (allStay 0)) (k : Fin 3) (hk : k ≠ 0) :
    NoContagionPeriphery v α d R L k := by
  rw [eqW_centre v α d R L p.L_lt, centre_le p] at h
  obtain ⟨hα, -, hd, hdR, hL0, hL⟩ := id p
  have hR : 0 < R := hd.trans hdR
  rw [repair_ii p k hk]
  set q := d / α with hq
  set r := d / R with hr
  have q0 : 0 < q := div_pos hd hα
  have r0 : 0 < r := div_pos hd hR
  have r1 : r < 1 := (div_lt_one hR).2 hdR
  have e : L * d / α = L * q := by rw [hq]; ring
  unfold CondII
  rw [e, ← hq, ← hr]
  rcases le_or_gt q 1 with h1 | h1
  · refine ⟨by nlinarith, ?_⟩
    have a : L / 2 * (1 + L / 2) * q ≤ L / 2 * (1 + L / 2) * 1 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have b : r * (1 + 2 * (L / 2) - (L / 2) ^ 2) ≤ 1 * (1 + 2 * (L / 2) - (L / 2) ^ 2) :=
      mul_le_mul_of_nonneg_right r1.le (by nlinarith)
    linarith
  · -- D0 > α: divide the central condition by α R
    have c : L * (q - r) ≤ 1 - r := by
      have e1 : L * (q - r) = L * d * (R - α) / (α * R) := by rw [hq, hr]; field_simp
      have e2 : 1 - r = α * (R - d) / (α * R) := by rw [hr]; field_simp
      rw [e1, e2]
      exact div_le_div_of_nonneg_right h (mul_pos hα hR).le
    have c' : L / 2 * q ≤ (1 - r) / 2 + L / 2 * r := by linarith
    have c'' : L / 2 * q ≤ 1 / 2 := by nlinarith
    refine ⟨by linarith, ?_⟩
    have m := mul_le_mul_of_nonneg_left c' (show 0 ≤ 1 + L / 2 by linarith)
    nlinarith [mul_nonneg (sub_nonneg.2 r1.le) (show 0 ≤ 1 + 5 * (L / 2) by linarith)]

theorem peripheral_contagion_imp_central {α d R L v : ℝ} (p : Params α d R L) (k : Fin 3)
    (hk : k ≠ 0) (h : ¬ NoContagionPeriphery v α d R L k) :
    ¬ EquilibriumW v α d R L 0 (allStay 0) := fun hc =>
  h (central_harmless_imp_peripheral_harmless p hc k hk)

/- The converse fails: α = 1/2, D0 = 1, R = 2, λ = 1/2. -/
theorem central_only (k : Fin 3) (hk : k ≠ 0) :
    ¬ EquilibriumW 0 (1/2) 1 2 (1/2) 0 (allStay 0) ∧ NoContagionPeriphery 0 (1/2) 1 2 (1/2) k := by
  have p : Params (1/2) 1 2 (1/2) := by constructor <;> norm_num
  exact ⟨(repair_i p).2 (by norm_num), (repair_ii p k hk).2 ⟨by norm_num, by unfold CondII; norm_num⟩⟩

/-! ## Further examples: an example for (i) that does not depend on the balance equation used -/

/- α = 1/2, D0 = 1, R = 2, λ = 13/50 > 1/4: the balance sheets (13) give D2 = D3 = 48/37 > D0 and
everyone staying at banks 2 and 3 is an equilibrium. -/
theorem example_i_robust (v : ℝ) :
    Params (1/2) 1 2 (13/50) ∧ (1/2 : ℝ) * (1 / 1 - 1 / 2) < 13/50 ∧
    (∀ D, Balance v (13/50) (fun _ => 2) 0 (withdraw (1/2) 1 (13/50) (allStay 0)) (allStay 0) D →
      D 1 = 48/37 ∧ D 2 = 48/37) ∧
    Equilibrium v (1/2) 1 2 (13/50) 0 (allStay 0) := by
  have h : Dc (1/2) 1 2 (13/50) 1 = 48/37 ∧ Dc (1/2) 1 2 (13/50) 2 = 48/37 := by
    constructor <;> simp [Dc] <;> norm_num
  refine ⟨by constructor <;> norm_num, by norm_num, fun D hD => ?_, ?_⟩
  · rw [balance_centre_iff _ _ _ _ _ (by norm_num)] at hD
    rw [hD]; exact h
  · rw [eq_centre _ _ _ _ _ (by norm_num), h.1]; norm_num

/- Equation (16), p.626, the form of (13) under the symmetry assumption, which section 5 drops:
(1 - π_ik D0/α) R + Σ_{j≠k} π_ji D_j = (2 - π_ik - π_ki) D_i. -/
def Eq16 (α d R L : ℝ) (k : Fin 3) (D : Fin 3 → ℝ) : Prop :=
  ∀ i, i ≠ k → (1 - π L i k * d / α) * R + ∑ j ∈ univ.erase k, π L j i * D j =
    (2 - π L i k - π L k i) * D i

/- Even with (16), banks 2 and 3 keep a value above D0 at the same parameters. -/
theorem example_i_eq16 (D : Fin 3 → ℝ) (h : Eq16 (1/2) 1 2 (13/50) 0 D) :
    D 1 = 32/29 ∧ D 2 = 32/29 := by
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  simp only [sum_erase3] at h1 h2
  simp [π] at h1 h2
  constructor <;> linarith

/- With (16) the example for (ii) still has a bank below D0 when everyone stays (bank 2 closed). -/
theorem example_ii_eq16 (D : Fin 3 → ℝ) (h : Eq16 (1/2) 1 (21/20) (1/2) 1 D) :
    D 0 = 21/16 ∧ D 2 = 147/160 := by
  have h1 := h 0 (by decide)
  have h2 := h 2 (by decide)
  simp only [sum_erase3] at h1 h2
  simp [π] at h1 h2
  constructor <;> linarith

end FPR6

#print axioms FPR6.unique_centre
#print axioms FPR6.unique_periphery
#print axioms FPR6.example_i
#print axioms FPR6.prop6i_false
#print axioms FPR6.example_ii
#print axioms FPR6.example_ii_WP5
#print axioms FPR6.prop6ii_false
#print axioms FPR6.repair_i
#print axioms FPR6.repair_i_strict
#print axioms FPR6.repair_i_threshold
#print axioms FPR6.repair_i_every
#print axioms FPR6.repair_ii
#print axioms FPR6.domain_needed
#print axioms FPR6.central_harmless_imp_peripheral_harmless
#print axioms FPR6.peripheral_contagion_imp_central
#print axioms FPR6.central_only
#print axioms FPR6.example_i_robust
#print axioms FPR6.example_i_eq16
#print axioms FPR6.example_ii_eq16
