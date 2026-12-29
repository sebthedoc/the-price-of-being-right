/- MZGAME.lean: the d-state game with the mean-zero cost (PROOF.md section 5), on top of GENG and of lattice system `MZ.Sys` (MZ.lean: definitions, signs, existence). -/
import GENG
import MZ

set_option linter.all false
set_option maxHeartbeats 1000000

namespace Exit

open Set Real Finset

variable {m N : ℕ}

/-- g(share of the others in state 0) times m/(m+1) in state 0, and -g/(m+1) in every other state -/
noncomputable def termMZ (g : ℝ → ℝ) (i : Fin N) (x : Fin N → Fin (m+1)) : ℝ :=
  if x i = 0 then g ((othD x i : ℝ)/((N:ℝ)-1)) * m/(m+1) else -(g ((othD x i : ℝ)/((N:ℝ)-1)))/(m+1)

/-- the value of a player outside state 0 who counts c others in it (s = rescaled time to go) -/
noncomputable def Wmz (d : ℝ) (g : ℝ → ℝ) (p : ℕ → ℝ → ℝ) (c : ℕ) (s : ℝ) : ℝ :=
  -(g 0)/d + 1/d * (g 0 - 1) * ∑ k ∈ range c, p (k+1) s

/-- the symmetric solution -/
noncomputable def solMZ (d : ℝ) (g : ℝ → ℝ) (lam p : ℕ → ℝ → ℝ) :
    Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ :=
  fun i x t => if x i = 0 then Wmz d g p (othD x i) (m*t) + lam (othD x i) (m*t) else Wmz d g p (othD x i) (m*t)

lemma othD_le (x : Fin N → Fin (m+1)) (i : Fin N) : othD x i ≤ N-1 := by
  unfold othD
  refine (card_filter_le _ _).trans ?_
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

/-- a player outside state 0 counts one more than a player j who is in it -/
lemma othD_out {x : Fin N → Fin (m+1)} {i j : Fin N} (hi : x i ≠ 0) (hj : x j = 0) : othD x j + 1 = othD x i := by
  have a : othD x i = (univ.filter fun l => x l = 0).card := by
    unfold othD
    rw [filter_erase, erase_eq_of_notMem (by simp [hi])]
  have b : othD x j + 1 = (univ.filter fun l => x l = 0).card := by
    unfold othD
    rw [filter_erase, card_erase_add_one]
    simp [hj]
  rw [a, b]

lemma Wmz_step (d : ℝ) (g : ℝ → ℝ) (p : ℕ → ℝ → ℝ) {c : ℕ} (c1 : 1 ≤ c) (s : ℝ) :
    Wmz d g p (c-1) s - Wmz d g p c s = -(1/d * (g 0 - 1) * p c s) := by
  obtain ⟨n, rfl⟩ : ∃ n, c = n+1 := ⟨c-1, by omega⟩
  unfold Wmz
  rw [Nat.add_sub_cancel, sum_range_succ]; ring

section
variable {M : ℕ} {g : ℝ → ℝ} {β : ℝ} {lam p : ℕ → ℝ → ℝ} (h : MZ.Sys β 1 1 g M lam p)
include h

lemma Wmz_der (d : ℝ) {c : ℕ} (cM : c ≤ M) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (Wmz d g p c) (-(1/d * (g 0 - 1) * (c * lam (c-1) s * p c s))) (Icc 0 1) s := by
  have S : HasDerivWithinAt (fun s => ∑ k ∈ range c, p (k+1) s) (-(c * lam (c-1) s * p c s)) (Icc 0 1) s := by
    induction c with
    | zero => simpa using hasDerivWithinAt_const s (Icc (0:ℝ) 1) (0:ℝ)
    | succ n ih =>
      have e : (fun s => ∑ k ∈ range (n+1), p (k+1) s)
          = fun s => (∑ k ∈ range n, p (k+1) s) + p (n+1) s := by
        funext s; rw [sum_range_succ]
      rw [e]
      refine ((ih (by omega)).add (h.p_eq (n+1) (by omega) cM s hs)).congr_deriv ?_
      have e1 : n+1-2 = n-1 := by omega
      rw [e1, Nat.add_sub_cancel]
      push_cast; ring
  unfold Wmz
  refine ((S.const_mul (1/d * (g 0 - 1))).const_add (-(g 0)/d)).congr_deriv ?_
  ring

lemma Wmz_init (d : ℝ) (A1 : g 0 - 1 ≠ 0) {c : ℕ} (cM : c ≤ M) : Wmz d g p c 0 = -(g ((c:ℝ)/M))/d := by
  have S : (g 0 - 1) * ∑ k ∈ range c, p (k+1) 0 = g 0 - g ((c:ℝ)/M) := by
    induction c with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih (by omega), h.p_init (n+1) (by omega) cM]
      have e : (((n+1 : ℕ) : ℝ) - 1) = n := by push_cast; ring
      rw [e, mul_div_cancel₀ _ A1]; ring
  unfold Wmz
  rw [mul_assoc, S]; ring

end

theorem sol_nashMZ (m0 : 0 < m) {M : ℕ} {g : ℝ → ℝ} (D : MZ.Data (1/(m+1)) 1 g) {lam p : ℕ → ℝ → ℝ}
    (h : MZ.Sys (1/(m+1)) 1 1 g M lam p) :
    NashSysG (termMZ g) (1/m) (solMZ (m+1) g lam p : Fin (M+1) → (Fin (M+1) → Fin (m+1)) → ℝ → ℝ) := by
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  have A1 : g 0 - 1 ≠ 0 := by have := D.gap; intro c; linarith
  set d : ℝ := m+1 with hd
  set sol : Fin (M+1) → (Fin (M+1) → Fin (m+1)) → ℝ → ℝ := solMZ d g lam p with hsol
  set E : Finset (Fin (m+1)) := univ.erase 0 with hE
  have Ec : (E.card : ℝ) = m := by rw [hE, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; simp
  -- a sum over the states which vanishes at state 0 and is constant elsewhere
  have states : ∀ a : ℝ, (∑ k : Fin (m+1), if k = 0 then (0:ℝ) else a) = m * a := fun a => by
    rw [← add_sum_erase univ (fun k : Fin (m+1) => if k = 0 then (0:ℝ) else a) (mem_univ 0),
      if_pos rfl, zero_add, sum_congr rfl (fun k hk => if_neg (ne_of_mem_erase hk)), sum_const,
      nsmul_eq_mul, ← hE, Ec]
  have cM : ∀ (x : Fin (M+1) → Fin (m+1)) (i : Fin (M+1)), othD x i ≤ M := fun x i => by
    simpa using othD_le x i
  constructor
  · intro i x t ht
    have s01 : (m:ℝ)*t ∈ Icc (0:ℝ) 1 := by
      refine ⟨mul_nonneg mr.le ht.1, ?_⟩
      have := mul_le_mul_of_nonneg_left ht.2 mr.le
      rwa [mul_one_div_cancel mr.ne'] at this
    set s : ℝ := (m:ℝ)*t with hs
    have lpos : ∀ n ≤ M, 0 ≤ lam n s := fun n nM => h.lam_nonneg D nM s01
    -- the rates
    have rate : ∀ (j : Fin (M+1)) (y : Fin (M+1) → Fin (m+1)) (k : Fin (m+1)),
        rateD sol j y k t = if y j = 0 ∧ k ≠ 0 then lam (othD y j) s else 0 := by
      intro j y k
      have l0 := lpos _ (cM y j)
      unfold rateD
      simp only [hsol, solMZ, Function.update_self, othD_update_self, ← hs]
      by_cases yj : y j = 0
      · by_cases k0 : k = 0
        · rw [if_pos yj, if_pos k0, if_neg (by simp [k0])]; simp
        · rw [if_pos yj, if_neg k0, if_pos ⟨yj, k0⟩, add_sub_cancel_left]
          exact max_eq_left l0
      · rw [if_neg yj, if_neg (show ¬(y j = 0 ∧ k ≠ 0) from fun h => yj h.1)]
        by_cases k0 : k = 0
        · rw [if_pos k0, sub_add_cancel_left]
          exact max_eq_right (neg_nonpos.2 l0)
        · rw [if_neg k0, sub_self, max_self]
    set c := othD x i with hc
    have inner : HasDerivWithinAt (fun u : ℝ => (m:ℝ)*u) (m*1) (Icc 0 (1/m)) t :=
      ((hasDerivAt_id t).const_mul (m:ℝ)).hasDerivWithinAt
    have maps : MapsTo (fun u : ℝ => (m:ℝ)*u) (Icc 0 (1/m)) (Icc 0 1) := fun u hu => by
      refine ⟨mul_nonneg mr.le hu.1, ?_⟩
      have := mul_le_mul_of_nonneg_left hu.2 mr.le
      rwa [mul_one_div_cancel mr.ne'] at this
    have dW := Wmz_der h d (cM x i) s01
    by_cases hi : x i = 0
    · have own : ∑ k, (rateD sol i x k t)^2 = m * (lam c s)^2 := by
        rw [← states]
        refine sum_congr rfl fun k _ => ?_
        rw [rate, ← hc]
        by_cases k0 : k = 0
        · simp [k0]
        · simp [hi, k0]
      have others : ∀ j ∈ univ.erase i, ∑ k, rateD sol j x k t * (sol i (Function.update x j k) t - sol i x t)
          = if x j = 0 then (m:ℝ) * (lam c s * (-(1/d * (g 0 - 1) * p c s) + (lam (c-1) s - lam c s))) else 0 := by
        intro j hj
        have ji := ne_of_mem_erase hj
        by_cases xj : x j = 0
        · rw [if_pos xj, ← states]
          refine sum_congr rfl fun k _ => ?_
          rw [rate, othD_both hi xj, ← hc]
          by_cases k0 : k = 0
          · simp [k0]
          · have c1 : 1 ≤ c := by
              have : j ∈ (univ.erase i).filter fun l => x l = 0 := mem_filter.2 ⟨hj, xj⟩
              rw [hc]; unfold othD
              exact card_pos.2 ⟨j, this⟩
            rw [if_neg k0, if_pos ⟨xj, k0⟩]
            simp only [hsol, solMZ, Function.update_of_ne ji.symm, if_pos hi, othD_leave ji xj k0, ← hc, ← hs]
            rw [← Wmz_step d g p c1 s]; ring
        · rw [if_neg xj]
          refine sum_eq_zero fun k _ => ?_
          rw [rate, if_neg (by simp [xj]), zero_mul]
      have S : ∑ j ∈ univ.erase i, ∑ k, rateD sol j x k t * (sol i (Function.update x j k) t - sol i x t)
          = (c:ℝ) * ((m:ℝ) * (lam c s * (-(1/d * (g 0 - 1) * p c s) + (lam (c-1) s - lam c s)))) := by
        rw [sum_congr rfl others, ← sum_filter, sum_const, nsmul_eq_mul]
        rfl
      have f : sol i x = fun u => Wmz d g p c (m*u) + lam c (m*u) := by
        funext u; simp only [hsol, solMZ, if_pos hi, ← hc]
      rw [own, S, f]
      have dl := h.lam_eq c (cM x i) s s01
      refine ((dW.add dl).comp t inner maps).congr_deriv ?_
      ring
    · have own : ∑ k, (rateD sol i x k t)^2 = 0 := by
        refine sum_eq_zero fun k _ => ?_
        rw [rate, if_neg (by simp [hi])]; ring
      have others : ∀ j ∈ univ.erase i, ∑ k, rateD sol j x k t * (sol i (Function.update x j k) t - sol i x t)
          = if x j = 0 then (m:ℝ) * (lam (c-1) s * (-(1/d * (g 0 - 1) * p c s))) else 0 := by
        intro j hj
        have ji := ne_of_mem_erase hj
        by_cases xj : x j = 0
        · have cj : othD x j + 1 = c := othD_out hi xj
          have c1 : 1 ≤ c := by omega
          rw [if_pos xj, ← states]
          refine sum_congr rfl fun k _ => ?_
          rw [rate]
          by_cases k0 : k = 0
          · simp [k0]
          · have ej : othD x j = c-1 := by omega
            rw [if_neg k0, if_pos ⟨xj, k0⟩, ej]
            simp only [hsol, solMZ, Function.update_of_ne ji.symm, if_neg hi, othD_leave ji xj k0, ← hc, ← hs]
            rw [← Wmz_step d g p c1 s]
        · rw [if_neg xj]
          refine sum_eq_zero fun k _ => ?_
          rw [rate, if_neg (by simp [xj]), zero_mul]
      have z : ((univ.erase i).filter fun l => x l = 0).card = c := hc.symm
      have S : ∑ j ∈ univ.erase i, ∑ k, rateD sol j x k t * (sol i (Function.update x j k) t - sol i x t)
          = (c:ℝ) * ((m:ℝ) * (lam (c-1) s * (-(1/d * (g 0 - 1) * p c s)))) := by
        rw [sum_congr rfl others, ← sum_filter, sum_const, nsmul_eq_mul, z]
      have f : sol i x = fun u => Wmz d g p c (m*u) := by
        funext u; simp only [hsol, solMZ, if_neg hi, ← hc]
      rw [own, S, f]
      refine (dW.comp t inner maps).congr_deriv ?_
      ring
  · intro i x
    have ic := cM x i
    have NM : (((M+1 : ℕ)):ℝ) - 1 = M := by push_cast; ring
    have dne : d ≠ 0 := by rw [hd]; positivity
    simp only [hsol, solMZ, termMZ, mul_zero, NM, Wmz_init h d A1 ic, h.lam_init _ ic]
    split
    · rw [← hd]; field_simp; rw [hd]; ring
    · rw [← hd]

theorem mz_exists (m0 : 0 < m) {M : ℕ} {g : ℝ → ℝ} (D : MZ.Data (1/(m+1)) 1 g) :
    ∃ v : Fin (M+1) → (Fin (M+1) → Fin (m+1)) → ℝ → ℝ, NashSysG (termMZ g) (1/m) v := by
  obtain ⟨lam, p, h⟩ := MZ.exists_sys D M (S := 1) zero_le_one
  exact ⟨_, sol_nashMZ m0 D h⟩

/-- **Every solution of the Nash system** has V(state 0) - V(state k) = lam_c. -/
theorem mz_nash_diff (m0 : 0 < m) {M : ℕ} {g : ℝ → ℝ} (D : MZ.Data (1/(m+1)) 1 g) {lam p : ℕ → ℝ → ℝ}
    (h : MZ.Sys (1/(m+1)) 1 1 g M lam p) {v : Fin (M+1) → (Fin (M+1) → Fin (m+1)) → ℝ → ℝ}
    (hv : NashSysG (termMZ g) (1/m) v) (i : Fin (M+1)) (x : Fin (M+1) → Fin (m+1)) (k : Fin (m+1)) (k0 : k ≠ 0)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/m)) :
    v i (Function.update x i 0) t - v i (Function.update x i k) t = lam (othD x i) (m*t) := by
  have sv := sol_nashMZ m0 D h
  rw [nash_uniqueG hv sv i _ t ht, nash_uniqueG hv sv i _ t ht]
  unfold solMZ
  rw [Function.update_self, Function.update_self, if_pos rfl, if_neg k0, othD_update_self, othD_update_self,
    add_sub_cancel_left]

/-- the players outside state 0 do not care in which of the other states they are -/
theorem mz_nash_others (m0 : 0 < m) {M : ℕ} {g : ℝ → ℝ} (D : MZ.Data (1/(m+1)) 1 g) {lam p : ℕ → ℝ → ℝ}
    (h : MZ.Sys (1/(m+1)) 1 1 g M lam p) {v : Fin (M+1) → (Fin (M+1) → Fin (m+1)) → ℝ → ℝ}
    (hv : NashSysG (termMZ g) (1/m) v) (i : Fin (M+1)) (x : Fin (M+1) → Fin (m+1)) (k k' : Fin (m+1))
    (k0 : k ≠ 0) (k0' : k' ≠ 0) (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/m)) :
    v i (Function.update x i k) t = v i (Function.update x i k') t := by
  have sv := sol_nashMZ m0 D h
  rw [nash_uniqueG hv sv i _ t ht, nash_uniqueG hv sv i _ t ht]
  unfold solMZ
  rw [Function.update_self, Function.update_self, if_neg k0, if_neg k0', othD_update_self, othD_update_self]

end Exit

#print axioms Exit.mz_nash_others
#print axioms Exit.mz_exists
#print axioms Exit.mz_nash_diff
