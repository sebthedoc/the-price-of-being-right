/- LAWG.lean: the law of the number of players in state 0, for any number of states m+1 and any value
function with the symmetric structure V_state0 - V_statej = lam_c(m t) >= 0, V_state1 = ... = V_statem.
`Fwd`, `Master`, `lev`, `Lc` are those of COUNT.lean; the Nash system is `Exit.NashSysG` of GENG.lean. -/
import COUNT
import GENG

set_option linter.all false
set_option maxHeartbeats 800000

namespace LAWG

open Set Real Finset Exit COUNT

variable {m N : ℕ}

/-- the symmetric structure of the value function. lam c u is V_state0 - V_statej for a player with c
other players in state 0, at time to go t with u = m t. -/
structure Sym (T : ℝ) (v : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ) (lam : ℕ → ℝ → ℝ) : Prop where
  diff : ∀ i x, ∀ j : Fin (m+1), j ≠ 0 → ∀ t ∈ Icc 0 T,
    v i (Function.update x i 0) t - v i (Function.update x i j) t = lam (othD x i) (m*t)
  others : ∀ i x, ∀ j j' : Fin (m+1), j ≠ 0 → j' ≠ 0 → ∀ t ∈ Icc 0 T,
    v i (Function.update x i j) t = v i (Function.update x i j') t
  nonneg : ∀ n < N, ∀ t ∈ Icc 0 T, 0 ≤ lam n (m*t)

/-- the feedback rates: only players in state 0 move, each to every other state at rate lam_(lev-1) -/
theorem rates_of_sym {T : ℝ} {v : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ} {lam : ℕ → ℝ → ℝ} (h : Sym T v lam)
    (y : Fin N → Fin (m+1)) (j : Fin N) (k : Fin (m+1)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    rateD v j y k t = if y j = 0 ∧ k ≠ 0 then lam (lev y - 1) (m*t) else 0 := by
  have nn : ∀ z : Fin N → Fin (m+1), 0 ≤ lam (othD z j) (m*t) := fun z => by
    refine h.nonneg _ ?_ t ht
    have : othD z j ≤ (univ.erase j).card := card_filter_le _ _
    rw [card_erase_of_mem (Finset.mem_univ _), card_univ, Fintype.card_fin] at this
    have := j.pos
    omega
  unfold rateD
  by_cases hj : y j = 0
  · have y0 : Function.update y j 0 = y := by rw [← hj]; exact Function.update_eq_self _ _
    by_cases k0 : k = 0
    · rw [if_neg (fun e => e.2 k0), k0, y0, sub_self, max_self]
    · rw [if_pos ⟨hj, k0⟩, ← othD_lev hj]
      have d := h.diff j y k k0 t ht
      rw [y0] at d
      rw [d]
      exact max_eq_left (nn y)
  · rw [if_neg (fun e => hj e.1)]
    have own : Function.update y j (y j) = y := Function.update_eq_self _ _
    by_cases k0 : k = 0
    · have d := h.diff j y (y j) hj t ht
      rw [own] at d
      rw [k0]
      exact max_eq_right (by have := nn y; linarith)
    · have d := h.others j y (y j) k hj k0 t ht
      rw [own] at d
      rw [d, sub_self, max_self]

/-! ## The chain for given rates a n tau -/

/-- rates a(lev - 1, tau) from state 0 to each other state -/
def R (a : ℕ → ℝ → ℝ) (y : Fin N → Fin (m+1)) (j : Fin N) (k : Fin (m+1)) (τ : ℝ) : ℝ :=
  if y j = 0 ∧ k ≠ 0 then a (lev y - 1) τ else 0

lemma R_cont {a : ℕ → ℝ → ℝ} (ac : ∀ n, Continuous (a n)) (y : Fin N → Fin (m+1)) (j : Fin N) (k : Fin (m+1)) :
    Continuous fun τ => R a y j k τ := by
  by_cases c : y j = 0 ∧ k ≠ 0
  · have e : (fun τ => R a y j k τ) = a (lev y - 1) := funext fun τ => if_pos c
    rw [e]; exact ac _
  · have e : (fun τ => R a y j k τ) = fun _ => (0:ℝ) := funext fun τ => if_neg c
    rw [e]; exact continuous_const

lemma lev_pos {y : Fin N → Fin (m+1)} {j : Fin N} (hj : y j = 0) : 0 < lev y :=
  card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩

/-- the total effect of all jumps from y on a function of the count -/
lemma jumpsG (a : ℕ → ℝ → ℝ) (y : Fin N → Fin (m+1)) (f : ℕ → ℝ) (τ : ℝ) :
    ∑ j, ∑ k, R a y j k τ * (f (lev (Function.update y j k)) - f (lev y))
      = (lev y : ℝ) * m * a (lev y - 1) τ * (f (lev y - 1) - f (lev y)) := by
  set c := a (lev y - 1) τ * (f (lev y - 1) - f (lev y)) with hc
  have one : ∀ j, ∑ k, R a y j k τ * (f (lev (Function.update y j k)) - f (lev y))
      = if y j = 0 then (m:ℝ) * c else 0 := by
    intro j
    by_cases hj : y j = 0
    · rw [if_pos hj]
      have o : ∀ k : Fin (m+1), R a y j k τ * (f (lev (Function.update y j k)) - f (lev y))
          = if k = 0 then 0 else c := fun k => by
        unfold R
        by_cases k0 : k = 0
        · rw [if_neg (fun e => e.2 k0), if_pos k0, zero_mul]
        · rw [if_pos ⟨hj, k0⟩, if_neg k0, lev_update hj k0]
      rw [sum_congr rfl fun k _ => o k, ← add_sum_erase univ (fun k : Fin (m+1) => if k = 0 then (0:ℝ) else c)
        (Finset.mem_univ 0), if_pos rfl, zero_add, sum_congr rfl (fun k hk => if_neg (ne_of_mem_erase hk)),
        sum_const, nsmul_eq_mul, card_erase_of_mem (Finset.mem_univ _), card_univ, Fintype.card_fin,
        Nat.add_sub_cancel]
    · rw [if_neg hj]
      refine sum_eq_zero fun k _ => ?_
      unfold R
      rw [if_neg (fun e => hj e.1), zero_mul]
  rw [sum_congr rfl fun j _ => one j, ← sum_filter, sum_const, nsmul_eq_mul]
  show (lev y : ℝ) * ((m:ℝ) * c) = _
  rw [hc]; ring

variable {T : ℝ} {v : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ} {a : ℕ → ℝ → ℝ}
  (ac : ∀ n, Continuous (a n)) (an : ∀ n τ, 0 ≤ a n τ)
  (rates : ∀ j y k, ∀ τ ∈ Icc 0 T, rateD v j y k (T-τ) = R a y j k τ)

include ac rates in
lemma exists_of_rates (init : (Fin N → Fin (m+1)) → ℝ) : ∃ p, (∀ x, p x 0 = init x) ∧ Master T v p := by
  set w : (Fin N → Fin (m+1)) → (Fin N → Fin (m+1)) → ℝ → ℝ :=
    fun y x τ => ∑ j, ∑ k, if Function.update y j k = x then R a y j k τ else 0 with hw
  set r : ℕ → ℝ → ℝ := fun c τ => (c:ℝ) * m * a (c-1) τ with hr
  obtain ⟨p, p0, pd⟩ := exists_solution (lev (m := m) (N := N)) N w r init
    (fun c => continuous_const.mul (ac _))
    (fun y x => continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ => by
      by_cases h : Function.update y j k = x
      · simp only [if_pos h]; exact R_cont ac y j k
      · simp only [if_neg h]; exact continuous_const)
    lev_le (fun y x h s => by
      refine sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
      split
      · rename_i e
        unfold R
        refine if_neg fun c => h ?_
        have l := lev_update c.1 c.2
        have pos := lev_pos c.1
        rw [e] at l
        omega
      · rfl)
  refine ⟨p, p0, fun x τ hτ => ?_⟩
  refine (pd x τ).hasDerivWithinAt.congr_deriv ?_
  have out : r (lev x) τ = ∑ j, ∑ k, R a x j k τ := by
    have h := jumpsG a x (fun c => if c = lev x then 0 else 1) τ
    simp only [hr]
    rcases Nat.eq_zero_or_pos (lev x) with z | z
    · have none : ∀ j, x j ≠ 0 := fun j hj => by
        have := lev_pos hj
        omega
      rw [z, Nat.cast_zero, zero_mul, zero_mul]
      refine (sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_).symm
      unfold R; rw [if_neg fun c => none j c.1]
    · have ne : lev x - 1 ≠ lev x := by omega
      simp only [if_neg ne, if_true, sub_zero, mul_one] at h
      rw [← h]
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      by_cases c : x j = 0 ∧ k ≠ 0
      · rw [lev_update c.1 c.2, if_neg ne, mul_one]
      · unfold R; rw [if_neg c, zero_mul]
  have rhs : ∑ y, ∑ j, ∑ k, rateD v j y k (T-τ) * p y τ *
        ((if Function.update y j k = x then 1 else 0) - (if y = x then 1 else 0))
      = (∑ y, w y x τ * p y τ) - ∑ y, (if y = x then p y τ * ∑ j, ∑ k, R a y j k τ else 0) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    have e : (if y = x then p y τ * ∑ j, ∑ k, R a y j k τ else 0)
        = ∑ j, ∑ k, (if y = x then p y τ * R a y j k τ else 0) := by
      split
      · simp only [mul_sum]
      · simp only [sum_const_zero]
    rw [e]
    simp only [hw, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [rates j y k τ hτ]
    split <;> split <;> ring
  rw [rhs, sum_ite_eq' univ x, if_pos (Finset.mem_univ _), ← out]
  ring

include ac an rates in
lemma nonneg_of_rates (p : (Fin N → Fin (m+1)) → ℝ → ℝ) (p0 : ∀ x, 0 ≤ p x 0) (h : Master T v p) :
    ∀ x, ∀ τ ∈ Icc 0 T, 0 ≤ p x τ := by
  have R0 : ∀ (y : Fin N → Fin (m+1)) j k τ, 0 ≤ R a y j k τ := fun y j k τ => by
    unfold R; split
    · exact an _ _
    · exact le_rfl
  have main : ∀ d (x : Fin N → Fin (m+1)), N < lev x + d → ∀ τ ∈ Icc 0 T, 0 ≤ p x τ := by
    intro d
    induction d with
    | zero => intro x hx; have := lev_le x; omega
    | succ d ih =>
      intro x hx
      set c : ℝ → ℝ := fun τ => ∑ j, ∑ k, R a x j k τ * (if Function.update x j k = x then 0 else 1) with hc
      set q : ℝ → ℝ := fun τ => ∑ y, ∑ j, ∑ k,
        if Function.update y j k = x ∧ y ≠ x then R a y j k τ * p y τ else 0 with hq
      have cc : Continuous c := continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
        (R_cont ac x j k).mul continuous_const
      refine scalar_nonneg cc (q := q) (fun τ hτ => ?_) (fun τ hτ => ?_) (p0 x)
      · refine (h x τ hτ).congr_deriv ?_
        have split : ∀ y j k, rateD v j y k (T-τ) * p y τ *
              ((if Function.update y j k = x then 1 else 0) - (if y = x then 1 else 0))
            = (if Function.update y j k = x ∧ y ≠ x then R a y j k τ * p y τ else 0)
              - (if y = x then R a y j k τ * (if Function.update y j k = x then 0 else 1) * p y τ else 0) := by
          intro y j k
          rw [rates j y k τ hτ]
          by_cases e1 : Function.update y j k = x <;> by_cases e2 : y = x
          · simp only [if_pos e1, if_neg (show ¬(Function.update y j k = x ∧ y ≠ x) from fun e => e.2 e2), if_pos e2]
            ring
          · simp only [if_pos e1, if_pos (show Function.update y j k = x ∧ y ≠ x from ⟨e1, e2⟩), if_neg e2]
            ring
          · simp only [if_neg e1, if_neg (show ¬(Function.update y j k = x ∧ y ≠ x) from fun e => e1 e.1), if_pos e2]
            ring
          · simp only [if_neg e1, if_neg (show ¬(Function.update y j k = x ∧ y ≠ x) from fun e => e1 e.1), if_neg e2]
            ring
        simp only [split, sum_sub_distrib]
        have own : ∑ y, ∑ j, ∑ k, (if y = x then
              R a y j k τ * (if Function.update y j k = x then 0 else 1) * p y τ else 0) = c τ * p x τ := by
          rw [sum_eq_single x]
          · simp only [if_true, hc, sum_mul]
          · intro y _ ne
            exact sum_eq_zero fun j _ => sum_eq_zero fun k _ => if_neg ne
          · exact fun q => absurd (Finset.mem_univ _) q
        rw [own]
        simp only [hq]
        ring
      · refine sum_nonneg fun y _ => sum_nonneg fun j _ => sum_nonneg fun k _ => ?_
        split
        · rename_i e
          by_cases cnd : y j = 0 ∧ k ≠ 0
          · have l := lev_update cnd.1 cnd.2
            have pos := lev_pos cnd.1
            rw [e.1] at l
            exact mul_nonneg (R0 _ _ _ _) (ih y (by omega) τ hτ)
          · have z : R a y j k τ = 0 := by unfold R; rw [if_neg cnd]
            rw [z, zero_mul]
        · exact le_rfl
  intro x τ hτ
  exact main (N+1) x (by omega) τ hτ

include rates in
lemma law_of_rates (m0 : 0 < m) (p : (Fin N → Fin (m+1)) → ℝ → ℝ) (h : Master T v p) :
    ∀ c ≤ N, ∀ s ∈ Icc 0 (m*T), HasDerivWithinAt (Lc m p c)
      (-((c:ℝ) * a (c-1) (s/m)) * Lc m p c s + ((c+1 : ℕ):ℝ) * a c (s/m) * Lc m p (c+1) s) (Icc 0 (m*T)) s := by
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  intro c _ s hs
  have mem : MapsTo (fun s : ℝ => s/m) (Icc 0 (m*T)) (Icc 0 T) := by
    intro u hu
    refine ⟨div_nonneg hu.1 mr.le, ?_⟩
    rw [div_le_iff₀ mr, mul_comm]; exact hu.2
  have τm := mem hs
  have d : HasDerivWithinAt (Lc m p c) (∑ x, (∑ y, ∑ j, ∑ k, rateD v j y k (T-s/m) * p y (s/m) *
      ((if Function.update y j k = x then 1 else 0) - (if y = x then 1 else 0)))
        * ((if lev x = c then 1 else 0) * (1/m))) (Icc 0 (m*T)) s := by
    have f : Lc m p c = fun s => ∑ x, if lev x = c then p x (s/m) else 0 := rfl
    rw [f]
    refine HasDerivWithinAt.fun_sum fun x _ => ?_
    have inner : HasDerivWithinAt (fun s : ℝ => s/m) (1/m) (Icc 0 (m*T)) s :=
      ((hasDerivAt_id s).div_const (m:ℝ)).hasDerivWithinAt
    have comp := (h x (s/m) τm).comp s inner mem
    by_cases q : lev x = c
    · simp only [if_pos q, one_mul]; exact comp
    · simp only [if_neg q, zero_mul, mul_zero]; exact hasDerivWithinAt_const _ _ _
  refine d.congr_deriv ?_
  rw [dual (fun y j k => rateD v j y k (T-s/m)) (fun y => p y (s/m))
    (fun x => (if lev x = c then 1 else 0) * (1/m))]
  set l := fun n => a n (s/m) with hl
  have term : ∀ y : Fin N → Fin (m+1), p y (s/m) * (∑ j, ∑ k, rateD v j y k (T-s/m) *
        ((if lev (Function.update y j k) = c then 1 else 0) * (1/m) - (if lev y = c then 1 else 0) * (1/m)))
      = ((c+1 : ℕ):ℝ) * l c * (if lev y = c+1 then p y (s/m) else 0)
        - (c:ℝ) * l (c-1) * (if lev y = c then p y (s/m) else 0) := by
    intro y
    have e : ∑ j, ∑ k, rateD v j y k (T-s/m) *
          ((if lev (Function.update y j k) = c then 1 else 0) * (1/m) - (if lev y = c then 1 else 0) * (1/m))
        = (lev y : ℝ) * m * l (lev y - 1) *
            ((if lev y - 1 = c then 1 else 0) * (1/m) - (if lev y = c then 1 else 0) * (1/m)) := by
      have j := jumpsG a y (fun n => (if n = c then 1 else 0) * (1/m)) (s/m)
      rw [← j]
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      rw [rates j y k (s/m) τm]
    have m1 : (m:ℝ) ≠ 0 := mr.ne'
    have flat : (lev y : ℝ) * m * l (lev y - 1) *
            ((if lev y - 1 = c then 1 else 0) * (1/m) - (if lev y = c then 1 else 0) * (1/m))
        = (lev y : ℝ) * l (lev y - 1) * ((if lev y - 1 = c then 1 else 0) - (if lev y = c then 1 else 0)) := by
      field_simp
    have up : (lev y : ℝ) * l (lev y - 1) * (if lev y - 1 = c then 1 else 0)
        = ((c+1 : ℕ):ℝ) * l c * (if lev y = c+1 then 1 else 0) := by
      by_cases e1 : lev y = c+1
      · have e2 : lev y - 1 = c := by omega
        rw [if_pos e1, if_pos e2, e2, e1]
      · by_cases z : lev y = 0
        · rw [if_neg e1, z]; simp
        · rw [if_neg e1, if_neg (show lev y - 1 ≠ c by omega)]; ring
    have dn : (lev y : ℝ) * l (lev y - 1) * (if lev y = c then 1 else 0)
        = (c:ℝ) * l (c-1) * (if lev y = c then 1 else 0) := by
      by_cases e1 : lev y = c
      · rw [if_pos e1, e1]
      · rw [if_neg e1]; ring
    have i1 : (if lev y = c+1 then p y (s/m) else 0) = p y (s/m) * (if lev y = c+1 then 1 else 0) := by
      split <;> simp
    have i2 : (if lev y = c then p y (s/m) else 0) = p y (s/m) * (if lev y = c then 1 else 0) := by
      split <;> simp
    rw [e, flat, mul_sub, up, dn, i1, i2]
    ring
  rw [sum_congr rfl fun y _ => term y, sum_sub_distrib, ← mul_sum, ← mul_sum]
  simp only [Lc, hl]
  push_cast
  ring

/-! ## The general law of the count, for a Nash solution with symmetric structure -/

/-- the initial law of the count for a fixed starting configuration -/
lemma init_delta (p : (Fin N → Fin (m+1)) → ℝ → ℝ) (x0 : Fin N → Fin (m+1))
    (p0 : ∀ x, p x 0 = if x = x0 then 1 else 0) (c : ℕ) : Lc m p c 0 = if c = lev x0 then 1 else 0 := by
  simp only [Lc, zero_div, p0]
  by_cases q : c = lev x0
  · rw [if_pos q, sum_eq_single x0]
    · rw [if_pos q.symm, if_pos rfl]
    · intro x _ ne; rw [if_neg ne]; split <;> rfl
    · exact fun e => absurd (Finset.mem_univ _) e
  · rw [if_neg q]
    refine sum_eq_zero fun x _ => ?_
    by_cases e : x = x0
    · rw [e, if_neg (Ne.symm q)]
    · rw [if_neg e]; split <;> rfl

lemma Lc_top (p : (Fin N → Fin (m+1)) → ℝ → ℝ) (c : ℕ) (hc : N < c) (s : ℝ) : Lc m p c s = 0 :=
  sum_eq_zero fun x _ => if_neg (by have := lev_le x; omega)

/-- the rates lam_n made into functions on all of R, read off the value function -/
lemma clamped {tc : Fin N → (Fin N → Fin (m+1)) → ℝ} {T : ℝ} (m0 : 0 < m) (T0 : 0 ≤ T)
    {v : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ} {lam : ℕ → ℝ → ℝ} (hv : Exit.NashSysG tc T v)
    (hs : Sym T v lam) :
    ∃ a : ℕ → ℝ → ℝ, (∀ n, Continuous (a n)) ∧ (∀ n τ, 0 ≤ a n τ) ∧
      (∀ n < N, ∀ τ ∈ Icc 0 T, a n τ = lam n (m*(T-τ))) ∧
      (∀ j y k, ∀ τ ∈ Icc 0 T, rateD v j y k (T-τ) = R a y j k τ) := by
  set cl : ℝ → ℝ := fun τ => max 0 (min (T-τ) T) with hcl
  have clm : ∀ τ, cl τ ∈ Icc 0 T := fun τ => ⟨le_max_left _ _, max_le T0 (min_le_right _ _)⟩
  have clc : Continuous cl := continuous_const.max ((continuous_const.sub continuous_id).min continuous_const)
  have clv : ∀ τ ∈ Icc 0 T, cl τ = T - τ := fun τ hτ => by
    simp only [hcl]
    rw [min_eq_left (by linarith [hτ.1]), max_eq_right (by linarith [hτ.2])]
  have k1 : (Fin.last m : Fin (m+1)) ≠ 0 := by
    intro e
    have := congrArg Fin.val e
    simp at this
    omega
  have ex : ∀ n, ∃ f : ℝ → ℝ, Continuous f ∧ (∀ τ, 0 ≤ f τ) ∧ (n < N → ∀ τ, f τ = lam n (m * cl τ)) := by
    intro n
    by_cases hn : n < N
    · set i : Fin N := ⟨0, by omega⟩ with hi
      obtain ⟨cfg, hcfg⟩ := cfg_existsD i (Fin.last m) k1
      have e : ∀ τ, lam n (m * cl τ) = v i (Function.update (cfg n) i 0) (cl τ)
          - v i (Function.update (cfg n) i (Fin.last m)) (cl τ) := fun τ => by
        rw [hs.diff i (cfg n) _ k1 _ (clm τ), hcfg n hn]
      have cv : ∀ y, Continuous fun τ => v i y (cl τ) := fun y => by
        have co : ContinuousOn (v i y) (Icc 0 T) := fun t ht => (hv.eq i y t ht).continuousWithinAt
        exact co.comp_continuous clc clm
      refine ⟨fun τ => lam n (m * cl τ), ?_, fun τ => hs.nonneg n hn _ (clm τ), fun _ _ => rfl⟩
      simp only [e]
      exact (cv _).sub (cv _)
    · exact ⟨fun _ => 0, continuous_const, fun _ => le_rfl, fun h => absurd h hn⟩
  choose a ac an av using ex
  have val : ∀ n < N, ∀ τ ∈ Icc 0 T, a n τ = lam n (m*(T-τ)) := fun n hn τ hτ => by
    rw [av n hn, clv τ hτ]
  refine ⟨a, ac, an, val, fun j y k τ hτ => ?_⟩
  have mem : T - τ ∈ Icc 0 T := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  rw [rates_of_sym hs y j k mem]
  unfold R
  split
  · rename_i c
    have := lev_le y
    have := lev_pos c.1
    rw [val (lev y - 1) (by omega) τ hτ]
  · rfl

/-- **The law of the count, general form.** m+1 >= 2 states, N players, any horizon T >= 0, any terminal
cost tc, v a solution of the Nash system with V_state0 - V_statej = lam_c(m t) >= 0 and equal values in the
states 1..m. Every solution p of the master equation, started with K0 players in state 0, has a count whose
law solves the forward equations of the pure death chain with rate c lam_(c-1)(m T - s) at level c, in the
time s = m tau; it is a probability law. -/
theorem count_law_general (m0 : 0 < m) {tc : Fin N → (Fin N → Fin (m+1)) → ℝ} {T : ℝ} (T0 : 0 ≤ T)
    {v : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ} {lam : ℕ → ℝ → ℝ} (hv : Exit.NashSysG tc T v)
    (hs : Sym T v lam) (p : (Fin N → Fin (m+1)) → ℝ → ℝ) (hp : Master T v p) (K0 : ℕ) (K0N : K0 ≤ N)
    (start : ∀ c ≤ N, Lc m p c 0 = if c = K0 then 1 else 0) :
    Fwd N K0 (fun c s => (c:ℝ) * lam (c-1) (m*T - s)) (Lc m p) (m*T) ∧
      (∀ c, ∀ s ∈ Icc 0 (m*T), 0 ≤ Lc m p c s) ∧ (∀ s ∈ Icc 0 (m*T), ∑ c ∈ range (N+1), Lc m p c s = 1) := by
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  obtain ⟨a, ac, an, val, rates⟩ := clamped m0 T0 hv hs
  set r : ℕ → ℝ → ℝ := fun c s => (c:ℝ) * a (c-1) (s/m) with hr
  have d := law_of_rates rates m0 p hp
  have F : Fwd N K0 r (Lc m p) (m*T) := ⟨fun c cN s hs' => d c cN s hs', fun c hc s => Lc_top p c hc s, start⟩
  have rc : ∀ k, Continuous (r k) := fun k =>
    continuous_const.mul ((ac _).comp (continuous_id.div_const _))
  have r0 : ∀ s, r 0 s = 0 := fun s => by simp [hr]
  have rn : ∀ k, ∀ s ∈ Icc (0:ℝ) (m*T), 0 ≤ r k s := fun k s _ => mul_nonneg (Nat.cast_nonneg _) (an _ _)
  refine ⟨⟨fun c cN s hs' => ?_, F.top, F.init⟩, fun c => chain_nonneg F rc rn c, chain_mass F r0 K0N⟩
  have mem : s/m ∈ Icc 0 T := by
    refine ⟨div_nonneg hs'.1 mr.le, ?_⟩
    rw [div_le_iff₀ mr, mul_comm]; exact hs'.2
  have ms : (m:ℝ) * (T - s/m) = m*T - s := by rw [mul_sub, mul_div_cancel₀ _ mr.ne']
  refine (F.eq c cN s hs').congr_deriv ?_
  have e1 : r c s = (c:ℝ) * lam (c-1) (m*T - s) := by
    simp only [hr]
    rcases Nat.eq_zero_or_pos c with z | z
    · simp [z]
    · rw [val (c-1) (by omega) _ mem, ms]
  have e2 : r (c+1) s * Lc m p (c+1) s = ((c+1 : ℕ):ℝ) * lam (c+1-1) (m*T - s) * Lc m p (c+1) s := by
    rcases cN.lt_or_eq with h | h
    · simp only [hr, Nat.add_sub_cancel]
      rw [val c h _ mem, ms]
    · rw [Lc_top p (c+1) (by omega), mul_zero, mul_zero]
  rw [e1, e2]

/-- existence of the law from any initial distribution -/
theorem master_exists_general (m0 : 0 < m) {tc : Fin N → (Fin N → Fin (m+1)) → ℝ} {T : ℝ} (T0 : 0 ≤ T)
    {v : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ} {lam : ℕ → ℝ → ℝ} (hv : Exit.NashSysG tc T v)
    (hs : Sym T v lam) (init : (Fin N → Fin (m+1)) → ℝ) : ∃ p, (∀ x, p x 0 = init x) ∧ Master T v p := by
  obtain ⟨a, ac, _, _, rates⟩ := clamped m0 T0 hv hs
  exact exists_of_rates ac rates init

/-- every solution with a nonnegative start is nonnegative -/
theorem master_nonneg_general (m0 : 0 < m) {tc : Fin N → (Fin N → Fin (m+1)) → ℝ} {T : ℝ} (T0 : 0 ≤ T)
    {v : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ} {lam : ℕ → ℝ → ℝ} (hv : Exit.NashSysG tc T v)
    (hs : Sym T v lam) (p : (Fin N → Fin (m+1)) → ℝ → ℝ) (p0 : ∀ x, 0 ≤ p x 0) (hp : Master T v p) :
    ∀ x, ∀ τ ∈ Icc 0 T, 0 ≤ p x τ := by
  obtain ⟨a, ac, an, _, rates⟩ := clamped m0 T0 hv hs
  exact nonneg_of_rates ac an rates p p0 hp

end LAWG

#print axioms LAWG.rates_of_sym
#print axioms LAWG.init_delta
#print axioms LAWG.count_law_general
#print axioms LAWG.master_exists_general
#print axioms LAWG.master_nonneg_general
