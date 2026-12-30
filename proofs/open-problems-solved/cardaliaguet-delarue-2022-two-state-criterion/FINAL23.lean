/- FINAL23.lean: package 23 joined.  Two states, g positive, nonincreasing.
(1) Theorem 1 (a) for the game (L21's L12.theorem1a).
(2) Theorem 1: the value differences converge to the planner's z in L^1 iff the planner has no jump
    (SHARP4J and HALFJ for the direction "only if").
(3) If the planner has a jump, the final share does not converge in probability for almost every (t,x)
    (L9's PATH.path_L1). -/
import SHARP4J
import THM1
import PATH

set_option linter.all false
set_option maxHeartbeats 1000000

namespace FINAL23

open Set Real Finset MeasureTheory Filter Exit
open scoped Topology NNReal

variable {g g' g1 g2 g3 : ℝ → ℝ} {β T : ℝ}

/-- the game with M_n + 1 players has a solution of its Nash system on [0,T] -/
def Solvable (g : ℝ → ℝ) (β T : ℝ) (M : ℕ → ℕ) : Prop :=
  ∀ n, ∃ v : Fin (M n + 1) → (Fin (M n + 1) → Fin (1+1)) → ℝ → ℝ, NashSysG (FIN.tsplit β g (M n)) T v

/-- the L^1 distance over (0,T) x (0,1) between the value differences and the planner's z tends to 0 -/
def Conv (g : ℝ → ℝ) (T : ℝ) (M : ℕ → ℕ)
    (v : (n : ℕ) → Fin (M n + 1) → (Fin (M n + 1) → Fin (1+1)) → ℝ → ℝ) : Prop :=
  Tendsto (fun n => ∫ t in (0:ℝ)..T, ∫ x in (0:ℝ)..1,
    |JOIN.gameP (v n) ⌊x * M n⌋₊ t - PLAN.zval g t x|) atTop (𝓝 0)

lemma one_T (T : ℝ) : ((1:ℕ):ℝ) * T = T := by rw [Nat.cast_one, one_mul]

lemma floor_le {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (M : ℕ) : ⌊x * M⌋₊ ≤ M := by
  refine Nat.floor_le_of_le ?_
  have := mul_le_mul_of_nonneg_right hx.2 (Nat.cast_nonneg (α := ℝ) M)
  rwa [one_mul] at this

lemma solvable (d : FIN.Data g g') (β0 : 0 ≤ β) (T0 : 0 < T) (M : ℕ → ℕ) : Solvable g β T M := by
  intro n
  obtain ⟨V, W, sys⟩ := FIN.exists_sys d β0 (S := ((1:ℕ):ℝ) * T) (by rw [one_T]; exact T0.le) (M n)
  exact ⟨_, FIN.red_nash (m := 1) d β0 sys⟩

/-- the game's value difference is p_floor(xM) of the one-way system -/
lemma gameP_eq (d : FIN.Data g g') (β0 : 0 ≤ β) {M : ℕ} {V W : ℕ → ℝ → ℝ}
    (sys : FIN.Sys β (((1:ℕ):ℝ) * T) g M V W) {v : Fin (M+1) → (Fin (M+1) → Fin (1+1)) → ℝ → ℝ}
    (hv : NashSysG (FIN.tsplit β g M) T v) {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Ioc (0:ℝ) 1) :
    JOIN.gameP v ⌊x * M⌋₊ t = JOIN.pN V W M t x := by
  have le := floor_le hx M
  have val := FIN.nash_reduced (m := 1) d β0 sys hv
  have c0 : JOIN.conf M ⌊x * M⌋₊ 0 = 0 := by simp [JOIN.conf]
  have one : (1 : Fin (1+1)) ≠ 0 := by decide
  unfold JOIN.gameP JOIN.pN FIN.pp
  rw [val 0 _ t ht, val 0 _ t ht, if_pos c0, Function.update_self, if_neg one, JOIN.othD_update,
    JOIN.othD_conf le, Nat.cast_one, one_mul]

/-- **the three definitions of p_N agree** on [0,T] x (0,1] -/
theorem pN_agree (M : ℕ → ℕ) (V W : ℕ → ℕ → ℝ → ℝ) (n : ℕ) {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Ioc (0:ℝ) 1) :
    PATH.pN T M V W n t x = JOIN.pN (V n) (W n) (M n) t x ∧
    L12.pN (V n) (W n) (M n) t x = JOIN.pN (V n) (W n) (M n) t x := by
  refine ⟨?_, rfl⟩
  unfold PATH.pN JOIN.pN
  rw [min_eq_left (floor_le hx (M n)), FIN.ext_eq _ ht]

/-- an integral over (0,T) x (0,1) only sees [0,T] x (0,1] -/
lemma int_congr (T0 : 0 < T) {f h : ℝ → ℝ → ℝ} (e : ∀ t ∈ Icc 0 T, ∀ x ∈ Ioc (0:ℝ) 1, f t x = h t x) :
    ∫ t in (0:ℝ)..T, ∫ x in (0:ℝ)..1, f t x = ∫ t in (0:ℝ)..T, ∫ x in (0:ℝ)..1, h t x := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le T0.le] at ht
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
  rw [Set.uIoc_of_le zero_le_one] at hx
  exact e t ht x hx

/-- **(1) Theorem 1 (a) for the game** -/
theorem theorem1a_game (d : FIN.Data g g') (β0 : 0 ≤ β) (T0 : 0 < T) (NJ : L12.NoJump g T) (M : ℕ → ℕ)
    (Mlim : Tendsto M atTop atTop) :
    Solvable g β T M ∧
    ∀ v : (n : ℕ) → Fin (M n + 1) → (Fin (M n + 1) → Fin (1+1)) → ℝ → ℝ,
      (∀ n, NashSysG (FIN.tsplit β g (M n)) T (v n)) → Conv g T M v := by
  refine ⟨solvable d β0 T0 M, fun v hv => ?_⟩
  have ex : ∀ N, ∃ V W, FIN.Sys β (((1:ℕ):ℝ) * T) g N V W := fun N =>
    FIN.exists_sys d β0 (by rw [one_T]; exact T0.le) N
  choose V W sys using ex
  have h := (L12.theorem1a d β0 T0 NJ V W (fun N => by have := sys N; rwa [one_T] at this)).comp Mlim
  refine h.congr fun n => int_congr T0 fun t ht x hx => ?_
  rw [gameP_eq d β0 (sys (M n)) (hv n) ht hx]
  rfl

lemma jump_of (nj : ¬ L12.NoJump g T) : ∃ t x ya yb : ℝ, 0 < t ∧ t < T ∧ 0 < x ∧ x < 1 ∧
    PLAN.IsMin g t x ya ∧ PLAN.IsMin g t x yb ∧ ya ≠ yb := by
  unfold L12.NoJump at nj
  push Not at nj
  obtain ⟨t, ht, x, hx, ya, yb, a, b, ne⟩ := nj
  exact ⟨t, x, ya, yb, ht.1, ht.2, hx.1, hx.2, a, b, ne⟩

/-- **(2) Theorem 1, g in C^3, every beta >= 0 outside E_g** -/
theorem theorem1_iff (C : PLAN.C3 g g1 g2 g3) (β0 : 0 ≤ β) (NE : SHARP4.NotExc β g g1 g2) (T0 : 0 < T)
    (M : ℕ → ℕ) (Mlim : Tendsto M atTop atTop) :
    Solvable g β T M ∧
    ∀ v : (n : ℕ) → Fin (M n + 1) → (Fin (M n + 1) → Fin (1+1)) → ℝ → ℝ,
      (∀ n, NashSysG (FIN.tsplit β g (M n)) T (v n)) → (Conv g T M v ↔ L12.NoJump g T) := by
  have d := SHARP4.fin_data C
  refine ⟨solvable d β0 T0 M, fun v hv => ⟨fun conv => ?_, fun nj => (theorem1a_game d β0 T0 nj M Mlim).2 v hv⟩⟩
  by_contra nj
  obtain ⟨t, x, ya, yb, t0, tT, x0, x1, ha, hb, ne⟩ := jump_of nj
  exact (SHARP4.theorem1b C β0 NE t0 tT x0 x1 ha hb ne M Mlim).2 v hv conv

/-- **(2) Theorem 1, g in C^1, beta = 0 or beta >= 1/2** -/
theorem theorem1_iff_C1 (d : FIN.Data g g') (hβ : β = 0 ∨ 1/2 ≤ β) (T0 : 0 < T) (M : ℕ → ℕ)
    (Mlim : Tendsto M atTop atTop) :
    Solvable g β T M ∧
    ∀ v : (n : ℕ) → Fin (M n + 1) → (Fin (M n + 1) → Fin (1+1)) → ℝ → ℝ,
      (∀ n, NashSysG (FIN.tsplit β g (M n)) T (v n)) → (Conv g T M v ↔ L12.NoJump g T) := by
  have β0 : 0 ≤ β := by rcases hβ with h | h <;> linarith
  refine ⟨solvable d β0 T0 M, fun v hv => ⟨fun conv => ?_, fun nj => (theorem1a_game d β0 T0 nj M Mlim).2 v hv⟩⟩
  by_contra nj
  obtain ⟨t, x, ya, yb, t0, tT, x0, x1, ha, hb, ne⟩ := jump_of nj
  have ex : ∀ n, ∃ V W, FIN.Sys β (((1:ℕ):ℝ) * T) g (M n) V W := fun n =>
    FIN.exists_sys d β0 (by rw [one_T]; exact T0.le) (M n)
  choose V W sys using ex
  exact HALF.theorem1b_high d hβ t0 x0 x1 ha hb ne tT (by rw [one_T]) M Mlim V W sys
    (SHARP4.sub_window d β0 t0 tT M v hv V W sys conv)

/-- the paths theorem of L9 turned into convergence of the game's value differences -/
lemma conv_of_final (d : FIN.Data g g') (β0 : 0 ≤ β) (T0 : 0 < T) (M : ℕ → ℕ) (Mlim : Tendsto M atTop atTop)
    (V W : ℕ → ℕ → ℝ → ℝ) (sys : ∀ n, FIN.Sys β T g (M n) (V n) (W n))
    (H : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), PATH.Final g T M V W t x) :
    ∃ v : (n : ℕ) → Fin (M n + 1) → (Fin (M n + 1) → Fin (1+1)) → ℝ → ℝ,
      (∀ n, NashSysG (FIN.tsplit β g (M n)) T (v n)) ∧ Conv g T M v := by
  have sys1 : ∀ n, FIN.Sys β (((1:ℕ):ℝ) * T) g (M n) (V n) (W n) := fun n => by rw [one_T]; exact sys n
  have hv := fun n => FIN.red_nash (m := 1) d β0 (sys1 n)
  refine ⟨_, hv, ?_⟩
  refine (PATH.path_L1 d β0 T0 sys Mlim H).congr fun n => int_congr T0 fun t ht x hx => ?_
  rw [gameP_eq d β0 (sys1 n) (hv n) ht hx, (pN_agree M V W n ht hx).1]

/-- **(3) paths, g in C^3, beta >= 0 outside E_g**: with a jump, the hypothesis of PATH.path_L1 fails -/
theorem no_final (C : PLAN.C3 g g1 g2 g3) (β0 : 0 ≤ β) (NE : SHARP4.NotExc β g g1 g2) (T0 : 0 < T)
    (nj : ¬ L12.NoJump g T) (M : ℕ → ℕ) (Mlim : Tendsto M atTop atTop)
    (V W : ℕ → ℕ → ℝ → ℝ) (sys : ∀ n, FIN.Sys β T g (M n) (V n) (W n)) :
    ¬ ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), PATH.Final g T M V W t x := by
  intro H
  obtain ⟨v, hv, conv⟩ := conv_of_final (SHARP4.fin_data C) β0 T0 M Mlim V W sys H
  exact nj (((theorem1_iff C β0 NE T0 M Mlim).2 v hv).1 conv)

/-- **(3) paths, g in C^1, beta = 0 or beta >= 1/2** -/
theorem no_final_C1 (d : FIN.Data g g') (hβ : β = 0 ∨ 1/2 ≤ β) (T0 : 0 < T) (nj : ¬ L12.NoJump g T)
    (M : ℕ → ℕ) (Mlim : Tendsto M atTop atTop)
    (V W : ℕ → ℕ → ℝ → ℝ) (sys : ∀ n, FIN.Sys β T g (M n) (V n) (W n)) :
    ¬ ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), PATH.Final g T M V W t x := by
  intro H
  have β0 : 0 ≤ β := by rcases hβ with h | h <;> linarith
  obtain ⟨v, hv, conv⟩ := conv_of_final d β0 T0 M Mlim V W sys H
  exact nj (((theorem1_iff_C1 d hβ T0 M Mlim).2 v hv).1 conv)

end FINAL23

#print axioms FINAL23.pN_agree
#print axioms FINAL23.theorem1a_game
#print axioms FINAL23.theorem1_iff
#print axioms FINAL23.theorem1_iff_C1
#print axioms FINAL23.no_final
#print axioms FINAL23.no_final_C1
