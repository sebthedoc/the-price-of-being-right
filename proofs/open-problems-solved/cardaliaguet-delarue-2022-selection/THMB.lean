/- THMB.lean: Theorem B, the exit cost, in one statement. -/
import COUNTJOIN
import GENG

set_option linter.all false
set_option maxHeartbeats 800000

namespace COUNT

open Set Real Finset Exit

variable {m : ℕ}

/-- the costs of the planner's flows from mu0 -/
def costs2 (T : ℝ) (mu0 : Fin (m+1) → ℝ) : Set ℝ := {c | ∃ mu al, AdmD T mu0 mu al ∧ c = cost2 T mu al}

/-- the running cost of a flow is at least A x/(1 + 3A/2) - A (end share), for every A >= 0 -/
lemma run_bound (m0 : 0 < m) {T : ℝ} (T0 : 0 < T) (mT : (m:ℝ)*T = 3) {mu0 : Fin (m+1) → ℝ} (h0 : 0 ≤ mu0 0)
    {mu al} (h : AdmD T mu0 mu al) {A : ℝ} (hA : 0 ≤ A) :
    0 ≤ mu T 0 ∧ A / (1 + A*3/2) * mu0 0 + G2 (mu T 0) - A * mu T 0 ≤ cost2 T mu al := by
  obtain ⟨x, a1, a0, adm, xT, run⟩ := reduceG m0 T0 h0 h
  rw [mT] at adm xT run
  have v := verif (by norm_num : (0:ℝ) ≤ 3) adm hA
  rw [xT] at v
  refine ⟨?_, ?_⟩
  · rw [← xT]; exact (adm.share 3 ⟨by norm_num, le_rfl⟩).1
  · unfold cost2
    linarith

/-- **The planner.** Horizon 3/m, start with share x = mu0 0 in (0,1] in state 0. The minimal cost is 7x/11;
a flow ending with share at least 1/100 costs at least 1/25 more, one ending with share at least 37/100 at
least 27/200 more. -/
theorem planner (m0 : 0 < m) {T : ℝ} (mT : (m:ℝ)*T = 3) {mu0 : Fin (m+1) → ℝ} (p0 : ∀ i, 0 ≤ mu0 i)
    (s0 : ∑ i, mu0 i = 1) (pos : 0 < mu0 0) :
    IsLeast (costs2 T mu0) (7/11 * mu0 0) ∧
    (∀ mu al, AdmD T mu0 mu al → 1/100 ≤ mu T 0 → 7/11 * mu0 0 + 1/25 ≤ cost2 T mu al) ∧
    (∀ mu al, AdmD T mu0 mu al → 37/100 ≤ mu T 0 → 7/11 * mu0 0 + 27/200 ≤ cost2 T mu al) ∧
    (∀ mu al, AdmD T mu0 mu al → cost2 T mu al = 7/11 * mu0 0 → mu T 0 < 1/100) := by
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  have T0 : 0 < T := by
    by_contra c
    push Not at c
    have := mul_nonpos_of_nonneg_of_nonpos mr.le c
    linarith
  have h1 : mu0 0 ≤ 1 := by
    rw [← s0]; exact single_le_sum (fun i _ => p0 i) (Finset.mem_univ 0)
  have g18 : 43/63 = G2 (1/18) := by rw [G2_high le_rfl]; norm_num
  have far : ∀ mu al, AdmD T mu0 mu al → 1/100 ≤ mu T 0 → 7/11 * mu0 0 + 1/25 ≤ cost2 T mu al := by
    intro mu al h hy
    rcases le_total (mu T 0) (1/18) with c | c
    · have r := (run_bound m0 T0 mT pos.le h (A := 6) (by norm_num)).2
      have e : (6:ℝ) / (1 + 6*3/2) = 3/5 := by norm_num
      rw [e] at r
      have low : 2/25 ≤ G2 (mu T 0) - 6 * mu T 0 := by
        rcases le_total (mu T 0) (1/24) with d | d
        · rw [G2_low (by linarith) d]; linarith
        · have := G2_mono d
          rw [G2_low (x := 1/24) (by norm_num) le_rfl] at this
          linarith
      linarith
    · have r := (run_bound m0 T0 mT pos.le h (A := 0) le_rfl).2
      have G := G2_mono c
      rw [← g18] at G
      simp only [zero_div, zero_mul, zero_add, sub_zero] at r
      linarith
  have all : ∀ mu al, AdmD T mu0 mu al → 7/11 * mu0 0 ≤ cost2 T mu al := by
    intro mu al h
    rcases le_total (mu T 0) (1/100) with c | c
    · have r := run_bound m0 T0 mT pos.le h (A := 14) (by norm_num)
      have e : (14:ℝ) / (1 + 14*3/2) = 7/11 := by norm_num
      rw [e, G2_low r.1 (by linarith)] at r
      linarith [r.2]
    · linarith [far mu al h c]
  obtain ⟨mu, al, adm, c⟩ := planner_upper m0 mT p0 s0 pos
  refine ⟨⟨⟨mu, al, adm, c.symm⟩, ?_⟩, far, fun mu al h hy => ?_, fun mu al h e => ?_⟩
  · rintro z ⟨mu', al', h', rfl⟩
    exact all mu' al' h'
  · have r := (run_bound m0 T0 mT pos.le h (A := 0) le_rfl).2
    have G := G2_mono hy
    rw [G2_high (by norm_num : (1:ℝ)/18 ≤ 37/100)] at G
    simp only [zero_div, zero_mul, zero_add, sub_zero] at r
    linarith
  · by_contra c
    push Not at c
    have := far mu al h c
    linarith

/-- the initial distribution with share x in state 0 and the rest spread evenly -/
noncomputable def spread (m : ℕ) (x : ℝ) : Fin (m+1) → ℝ := fun i => if i = 0 then x else (1-x)/m

/-- the derivative of the planner's value in the share of state 0 is 7/11 -/
theorem planner_value_deriv (m0 : 0 < m) {T : ℝ} (mT : (m:ℝ)*T = 3) {x : ℝ} (x0 : 0 < x) (x1 : x < 1) :
    HasDerivAt (fun y => sInf (costs2 T (spread m y))) (7/11) x := by
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  have val : ∀ y ∈ Ioo (0:ℝ) 1, sInf (costs2 T (spread m y)) = 7/11 * y := by
    intro y hy
    have p0 : ∀ i, 0 ≤ spread m y i := fun i => by
      unfold spread; split
      · exact hy.1.le
      · exact div_nonneg (by linarith [hy.2]) mr.le
    have s0 : ∑ i, spread m y i = 1 := by
      rw [Fin.sum_univ_succ]
      simp only [spread, if_true, Fin.succ_ne_zero, if_false, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
      ring
    have z : spread m y 0 = y := if_pos rfl
    have h := (planner m0 mT p0 s0 (by rw [z]; exact hy.1)).1.csInf_eq
    rwa [z] at h
  have d : HasDerivAt (fun y : ℝ => 7/11 * y) (7/11) x := by
    simpa using (hasDerivAt_id x).const_mul (7/11 : ℝ)
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds x0 x1] with y hy
  exact val y hy

/-- **Theorem B.** m+1 >= 2 states, M+1 players with M >= 10^6, horizon T = 3/m, terminal cost g2 in state 0.
(i) The Nash system has a solution and only one on [0,T].
For every solution v:
(ii) from every x0 with at least 4(M+1)/5 players in state 0, the law of the configuration exists, every
solution of the master equation is a probability, and with probability at least 0.999 at least 37% of the
players are in state 0 at time T;
(iii) for the planner starting from the game's own initial share: the minimal cost is 7x/11; every flow
ending with share at least 1/100 costs at least 1/25 more, one ending with share at least 37/100 at least
27/200 more; so every minimiser ends below 1/100;
(iv) the value difference at the start, with n >= 4M/5 other players in state 0, lies in [1/5, 1/5 + 1/1000]
(the derivative of the planner's value is 7/11, `planner_value_deriv`). -/
theorem theoremB (m : ℕ) (m0 : 0 < m) (M : ℕ) (hM : 1000000 ≤ M) (T : ℝ) (hT : T = 3/m) :
    (∃ v : Fin (M+1) → (Fin (M+1) → Fin (m+1)) → ℝ → ℝ, NashSysG g2 T v ∧
      ∀ v', NashSysG g2 T v' → ∀ i x, ∀ t ∈ Icc 0 T, v' i x t = v i x t) ∧
    ∀ v : Fin (M+1) → (Fin (M+1) → Fin (m+1)) → ℝ → ℝ, NashSysG g2 T v →
      (∀ x0 : Fin (M+1) → Fin (m+1), 4*(M+1) ≤ 5*lev x0 →
        ((∃ p, (∀ x, p x 0 = if x = x0 then 1 else 0) ∧ Master T v p) ∧
          ∀ p, (∀ x, p x 0 = if x = x0 then 1 else 0) → Master T v p →
            (∀ x, ∀ τ ∈ Icc 0 T, 0 ≤ p x τ) ∧ (∑ x, p x T = 1) ∧
            999/1000 ≤ ∑ x ∈ univ.filter (fun x : Fin (M+1) → Fin (m+1) =>
              (37/100) * ((M:ℝ)+1) ≤ (lev x : ℝ)), p x T) ∧
        ∀ mu0 : Fin (m+1) → ℝ, (∀ i, 0 ≤ mu0 i) → ∑ i, mu0 i = 1 → mu0 0 = (lev x0 : ℝ)/((M:ℝ)+1) →
          IsLeast (costs2 T mu0) (7/11 * mu0 0) ∧
          (∀ mu al, AdmD T mu0 mu al → 1/100 ≤ mu T 0 → 7/11 * mu0 0 + 1/25 ≤ cost2 T mu al) ∧
          (∀ mu al, AdmD T mu0 mu al → 37/100 ≤ mu T 0 → 7/11 * mu0 0 + 27/200 ≤ cost2 T mu al) ∧
          (∀ mu al, AdmD T mu0 mu al → cost2 T mu al = 7/11 * mu0 0 → mu T 0 < 1/100)) ∧
      (∀ (i : Fin (M+1)) (x : Fin (M+1) → Fin (m+1)), x i = 0 → 4*M ≤ 5*othD x i →
        ∀ j : Fin (m+1), j ≠ 0 → 1/5 ≤ v i x T - v i (Function.update x i j) T ∧
          v i x T - v i (Function.update x i j) T ≤ 1/5 + 1/1000) := by
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  have mT : (m:ℝ)*T = 3 := by rw [hT]; field_simp
  have T0 : 0 ≤ T := by rw [hT]; positivity
  have M0 : 0 < M := by omega
  have Mr : (0:ℝ) < M := by exact_mod_cast M0
  obtain ⟨w, hw⟩ := nash_exists (m := m) M M0 T
  refine ⟨⟨w, hw, fun v' h' i x t ht => nash_uniqueG h' hw i x t ht⟩, fun v hv => ⟨fun x0 hx0 => ?_, ?_⟩⟩
  · refine ⟨main_full m m0 M hM T hT v hv x0 hx0, fun mu0 p0 s0 e => ?_⟩
    have l0 : 0 < lev x0 := by omega
    have : 0 < mu0 0 := by
      rw [e]; exact div_pos (by exact_mod_cast l0) (by positivity)
    exact planner m0 mT p0 s0 this
  · intro i x xi n8 j j0
    have NM : (((M+1 : ℕ)):ℝ) - 1 = M := by push_cast; ring
    set gm : ℕ → ℝ := fun n => g2 ((n:ℝ)/M) with hgm
    have gp : ∀ n, 0 < gm n := fun n => g2_pos _
    have sv : NashSysG g2 T (solD gm : Fin (M+1) → (Fin (M+1) → Fin (m+1)) → ℝ → ℝ) :=
      sol_nashG gp (fun n => by rw [NM]) T
    have TT : T ∈ Icc 0 T := ⟨T0, le_rfl⟩
    set n := othD x i with hn
    have nM : n ≤ M := by
      have : othD x i ≤ (univ.erase i).card := card_filter_le _ _
      rw [card_erase_of_mem (Finset.mem_univ _), card_univ, Fintype.card_fin] at this
      omega
    have e : v i x T - v i (Function.update x i j) T = lam M n 3 := by
      rw [nash_uniqueG hv sv i x T TT, nash_uniqueG hv sv i _ T TT]
      unfold solD
      rw [Function.update_self, if_pos xi, if_neg j0, sub_zero, mT]
      rfl
    have share : (4:ℝ)/5 ≤ (n:ℝ)/M := by
      rw [le_div_iff₀ Mr]
      have : (4:ℝ)*M ≤ 5*n := by exact_mod_cast n8
      linarith
    have t3 : (3:ℝ) ∈ Icc (0:ℝ) 3 := ⟨by norm_num, le_rfl⟩
    have b3 : b 3 = 1/5 := by unfold b; norm_num
    have f3 : front 3 ≤ (n:ℝ)/M := by
      refine le_trans ?_ share
      unfold front
      norm_num
    have up := bound_holds M (by omega) n nM 3 t3 f3
    have low := (Exit.Path.barrier_bound M (by omega) 3 (by norm_num) le_rfl).2 n
    rw [bS_eq, b3] at low
    rw [b3] at up
    rw [e]
    exact ⟨low, up⟩

end COUNT

#print axioms COUNT.planner
#print axioms COUNT.planner_value_deriv
#print axioms COUNT.theoremB
