/- MZFINAL.lean: the theorem of PROOF.md section 3 in one statement (`MZ.main`).
States 0, 1, ..., m (d = m+1), N = M+1 players, horizon T = 1/m.
`Exit.NashSysG tc T v` (GENG): v i x t is the value of player i in the joint state x at time to go t; v solves
the Nash system of the game with terminal cost tc. `Exit.termMZ g` (MZGAME) is the mean-zero cost.
`LAWG.Master`/`COUNT.Master T v p`: p x tau is the law of the joint state at elapsed time tau when every player
uses the rates of v. `Exit.AdmD T mu0 mu al` (EXITD): an admissible flow of the control problem from mu0. -/
import MZPATH
import MZGAME
import MZPLAN
import LAWG

set_option linter.all false
set_option maxHeartbeats 800000

namespace MZ

open Set Real Finset Exit COUNT
open MeasureTheory

/-- G(y) = int_0^y g -/
noncomputable def Phi (g : ℝ → ℝ) (y : ℝ) : ℝ := ∫ z in (0:ℝ)..y, g z

/-- (a), (b), (d): the N-player game with m+1 states, M+1 players and the mean-zero cost of g -/
structure GameStatement (m M : ℕ) (g : ℝ → ℝ) : Prop where
  /-- (a) the Nash system has a solution ... -/
  exist : ∃ v : Fin (M+1) → (Fin (M+1) → Fin (m+1)) → ℝ → ℝ, NashSysG (termMZ g) (1/m) v
  /-- ... and only one -/
  unique : ∀ v v' : Fin (M+1) → (Fin (M+1) → Fin (m+1)) → ℝ → ℝ,
    NashSysG (termMZ g) (1/m) v → NashSysG (termMZ g) (1/m) v' → ∀ i x, ∀ t ∈ Icc (0:ℝ) (1/m), v i x t = v' i x t
  /-- (b) at the start (time to go 1/m): V_state0 - V_statej >= 1.99, j = 1..m, whatever the others do -/
  values : ∀ v : Fin (M+1) → (Fin (M+1) → Fin (m+1)) → ℝ → ℝ, NashSysG (termMZ g) (1/m) v →
    ∀ i x, ∀ j : Fin (m+1), j ≠ 0 → 1.99 ≤ v i (Function.update x i 0) (1/m) - v i (Function.update x i j) (1/m)
  /-- (d) started from any joint state x0, with k0 = lev x0 players in state 0: the law of the game exists, and
  every such law is a probability and puts at most exp(-k0/170) on "at least 0.3 k0 players in state 0",
  at every time in [T/2, T] -/
  paths : ∀ v : Fin (M+1) → (Fin (M+1) → Fin (m+1)) → ℝ → ℝ, NashSysG (termMZ g) (1/m) v →
    ∀ x0 : Fin (M+1) → Fin (m+1),
      (∃ p : (Fin (M+1) → Fin (m+1)) → ℝ → ℝ, (∀ x, p x 0 = if x = x0 then 1 else 0) ∧ Master (1/m) v p) ∧
      ∀ p : (Fin (M+1) → Fin (m+1)) → ℝ → ℝ, (∀ x, p x 0 = if x = x0 then 1 else 0) → Master (1/m) v p →
        (∀ τ ∈ Icc (0:ℝ) (1/m), (∀ x, 0 ≤ p x τ) ∧ ∑ x, p x τ = 1) ∧
        ∀ τ ∈ Icc (1/m/2 : ℝ) (1/m),
          ∑ x, (if 0.3 * (lev x0 : ℝ) ≤ (lev x : ℝ) then p x τ else 0) ≤ exp (-((lev x0 : ℝ)/170))

/-- (c) for the step cost -/
def StepControl (m M : ℕ) : Prop :=
  ∀ x : ℝ, 2/5 ≤ x → x ≤ 1 → ∀ mu0 : Fin (m+1) → ℝ, (∀ i, 0 ≤ mu0 i) → ∑ i, mu0 i = 1 → mu0 0 = x →
    let G := Phi (gstep (Astep (m+1)))
    -- the least cost is attained and equals uG G x
    IsLeast (costsG G (1/m) mu0) (uG G x) ∧
    -- every minimising flow ends with share 4x/9 in state 0 and is never below it
    (∀ mu al, AdmD (1/m) mu0 mu al → runD (1/m) mu al + G (mu (1/m) 0) ≤ uG G x →
      mu (1/m) 0 = 4*x/9 ∧ ∀ t ∈ Icc (0:ℝ) (1/m), 4*x/9 ≤ mu t 0) ∧
    HasDerivAt (uG G) (2/3) x ∧
    -- the minimiser against the game: k0 = x (M+1), any joint state y with fewer than 0.3 k0 players in 0
    (∀ k0 : ℝ, x = k0/((M:ℝ)+1) → ∀ y : Fin (M+1) → Fin (m+1), (lev y : ℝ) < 0.3 * k0 →
      ∀ mu al, AdmD (1/m) mu0 mu al → runD (1/m) mu al + G (mu (1/m) 0) ≤ uG G x →
        ∀ t ∈ Icc (0:ℝ) (1/m), 0.14 * x < mu t 0 - (lev y : ℝ)/((M:ℝ)+1))

/-- (c) for the smooth cost -/
def SmoothControl (m M : ℕ) : Prop :=
  ∀ x : ℝ, 1/2 ≤ x → x ≤ 1 → ∀ mu0 : Fin (m+1) → ℝ, (∀ i, 0 ≤ mu0 i) → ∑ i, mu0 i = 1 → mu0 0 = x →
    let G := Phi (gsm (Asm (m+1)))
    IsLeast (costsG G (1/m) mu0) (uG G x) ∧
    (∃ w, 44/100 * x ≤ w ∧ ∀ mu al, AdmD (1/m) mu0 mu al → runD (1/m) mu al + G (mu (1/m) 0) ≤ uG G x →
      mu (1/m) 0 = w ∧ ∀ t ∈ Icc (0:ℝ) (1/m), w ≤ mu t 0) ∧
    (∃ u', HasDerivAt (uG G) u' x ∧ |u' - 2/3| < exp (-97)) ∧
    (∀ k0 : ℝ, x = k0/((M:ℝ)+1) → ∀ y : Fin (M+1) → Fin (m+1), (lev y : ℝ) < 0.3 * k0 →
      ∀ mu al, AdmD (1/m) mu0 mu al → runD (1/m) mu al + G (mu (1/m) 0) ≤ uG G x →
        ∀ t ∈ Icc (0:ℝ) (1/m), 0.14 * x < mu t 0 - (lev y : ℝ)/((M:ℝ)+1))

/-- (a), (b), (d) from the lattice bound -/
theorem game {m M : ℕ} (m0 : 0 < m) {g : ℝ → ℝ} (D : Data (1/((m:ℝ)+1)) 1 g)
    (low : ∀ lam p : ℕ → ℝ → ℝ, Sys (1/((m:ℝ)+1)) 1 1 g M lam p →
      ∀ n ≤ M, ∀ s ∈ Icc (1/2:ℝ) 1, Z s 999 ≤ lam n s) : GameStatement m M g := by
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  have mT : (m:ℝ) * (1/m) = 1 := mul_one_div_cancel mr.ne'
  have T0 : (0:ℝ) ≤ 1/m := by positivity
  obtain ⟨lam, q, h⟩ := exists_sys D M (S := 1) zero_le_one
  have s01 : ∀ t ∈ Icc (0:ℝ) (1/m), (m:ℝ)*t ∈ Icc (0:ℝ) 1 := fun t ht =>
    ⟨mul_nonneg mr.le ht.1, mT ▸ mul_le_mul_of_nonneg_left ht.2 mr.le⟩
  refine ⟨mz_exists m0 D, fun v v' hv hv' => nash_uniqueG hv hv', fun v hv i x j j0 => ?_, fun v hv x0 => ?_⟩
  · rw [mz_nash_diff m0 D h hv i x j j0 (1/m) ⟨T0, le_rfl⟩, mT]
    have cM : othD x i ≤ M := by simpa using othD_le x i
    exact Z_one.trans (low lam q h _ cM 1 ⟨by norm_num, le_rfl⟩)
  have sym : LAWG.Sym (1/m) v lam := by
    refine ⟨fun i x j j0 t ht => mz_nash_diff m0 D h hv i x j j0 t ht,
      fun i x j j' j0 j0' t ht => mz_nash_others m0 D h hv i x j j' j0 j0' t ht, fun n nN t ht => ?_⟩
    exact h.lam_nonneg D (Nat.lt_succ_iff.1 nN) (s01 t ht)
  refine ⟨LAWG.master_exists_general m0 T0 hv sym _, fun p p0 hp => ?_⟩
  have start : ∀ c ≤ M+1, COUNT.Lc m p c 0 = if c = lev x0 then 1 else 0 := by
    intro c _
    unfold COUNT.Lc
    simp only [zero_div, p0]
    rw [sum_eq_single x0]
    · simp [eq_comm]
    · intro x _ xne; simp [xne]
    · exact fun q => absurd (Finset.mem_univ _) q
  obtain ⟨F, Fn, Fm⟩ := LAWG.count_law_general m0 T0 hv sym p hp (lev x0) (lev_le x0) start
  have Lc_at : ∀ τ c, COUNT.Lc m p c ((m:ℝ)*τ) = ∑ x, if lev x = c then p x τ else 0 := fun τ c => by
    unfold COUNT.Lc
    rw [mul_div_cancel_left₀ τ mr.ne']
  have lev_mem : ∀ x : Fin (M+1) → Fin (m+1), lev x ∈ range (M+1+1) := fun x =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (lev_le x))
  have count : ∀ (f : ℕ → Prop) [DecidablePred f], ∀ τ : ℝ,
      ∑ c ∈ range (M+1+1), (if f c then COUNT.Lc m p c ((m:ℝ)*τ) else 0) = ∑ x, if f (lev x) then p x τ else 0 := by
    intro f _ τ
    have e : ∀ c, (if f c then COUNT.Lc m p c ((m:ℝ)*τ) else 0)
        = ∑ x, if lev x = c then (if f (lev x) then p x τ else 0) else 0 := by
      intro c
      rw [Lc_at]
      split
      · rename_i fc
        refine sum_congr rfl fun x _ => ?_
        split
        · rename_i e; rw [if_pos (show f (lev x) by rw [e]; exact fc)]
        · rfl
      · rename_i fc
        refine (sum_eq_zero fun x _ => ?_).symm
        split
        · rename_i e; rw [if_neg (show ¬ f (lev x) by rw [e]; exact fc)]
        · rfl
    simp only [e]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_ite_eq (range (M+1+1)) (lev x), if_pos (lev_mem x)]
  refine ⟨fun τ hτ => ⟨fun x => LAWG.master_nonneg_general m0 T0 hv sym p
    (fun x => by rw [p0]; split <;> norm_num) hp x τ hτ, ?_⟩, fun τ hτ => ?_⟩
  · have ms : (m:ℝ)*τ ∈ Icc 0 ((m:ℝ)*(1/m)) := by rw [mT]; exact s01 τ hτ
    have a := Fm _ ms
    have b := count (fun _ => True) τ
    simp only [if_true] at b
    rw [← b]; exact a
  · have F' : Fwd (M+1) (lev x0) (fun c s => (c:ℝ) * lam (c-1) (1-s)) (COUNT.Lc m p) 1 := by
      have F1 := F
      rw [mT] at F1
      exact ⟨F1.eq, F1.top, F1.init⟩
    have sτ : (m:ℝ)*τ ∈ Icc (1/2:ℝ) 1 := by
      refine ⟨?_, mT ▸ mul_le_mul_of_nonneg_left hτ.2 mr.le⟩
      have := mul_le_mul_of_nonneg_left hτ.1 mr.le
      have e : (m:ℝ) * (1/m/2) = 1/2 := by field_simp
      rwa [e] at this
    have t := theorem2 (M := M) (lam := lam) (fun n nM => h.lam_cont nM) (fun n nM s hs => h.lam_nonneg D nM hs)
      (low lam q h) (K := M+1) le_rfl (lev_le x0) F' (fun _ _ _ _ => rfl) _ sτ
    rwa [count (fun c => 0.3 * (lev x0 : ℝ) ≤ (c:ℝ)) τ] at t

/-- G is the primitive of g: the functions used in MZPLAN -/
lemma costs_eq {m : ℕ} {G G' : ℝ → ℝ} (e : ∀ y, 0 ≤ y → G y = G' y) {T : ℝ} (T0 : 0 ≤ T) (mu0 : Fin (m+1) → ℝ) :
    costsG G T mu0 = costsG G' T mu0 := by
  ext c
  constructor
  · rintro ⟨mu, al, h, rfl⟩
    exact ⟨mu, al, h, by rw [e _ ((h.simplex T ⟨T0, le_rfl⟩).1 0)]⟩
  · rintro ⟨mu, al, h, rfl⟩
    exact ⟨mu, al, h, by rw [e _ ((h.simplex T ⟨T0, le_rfl⟩).1 0)]⟩

lemma uG_eq {G G' : ℝ → ℝ} (e : ∀ y, 0 ≤ y → G y = G' y) : uG G = uG G' := by
  funext x
  unfold uG
  congr 1
  refine image_congr fun r _ => ?_
  unfold fr
  rw [e _ (sq_nonneg r)]

/-- the last clause of (c): the minimiser stays 0.14 x above the game -/
lemma gap {M L : ℕ} {x k0 s w : ℝ} (x0 : 0 < x) (e : x = k0/((M:ℝ)+1)) (ly : (L:ℝ) < 0.3 * k0)
    (w44 : 44/100 * x ≤ w) (ws : w ≤ s) : 0.14 * x < s - (L:ℝ)/((M:ℝ)+1) := by
  have N0 : (0:ℝ) < (M:ℝ)+1 := by positivity
  have : (L:ℝ)/((M:ℝ)+1) < 0.3 * x := by
    rw [e, ← mul_div_assoc]
    exact div_lt_div_of_pos_right ly N0
  norm_num at this w44 ⊢
  linarith

theorem step_control {m M : ℕ} (m0 : 0 < m) : StepControl m M := by
  intro x x4 x1 mu0 p0 s0 hx
  have A0 : 0 < Astep (m+1) := by
    have := Astep_ge (d := m+1) (by omega); linarith
  have e : ∀ y, 0 ≤ y → Phi (gstep (Astep (m+1))) y = Gstep (Astep (m+1)) y := fun y y0 =>
    (Gstep_integral A0 y0).symm
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  have T0 : (0:ℝ) ≤ 1/m := by positivity
  intro G
  obtain ⟨a, b, c⟩ := plan_step m0 x4 x1 p0 s0 hx
  have a' : IsLeast (costsG G (1/m) mu0) (uG G x) := by
    rw [costs_eq e T0, uG_eq e]; exact a
  have b' : ∀ mu al, AdmD (1/m) mu0 mu al → runD (1/m) mu al + G (mu (1/m) 0) ≤ uG G x →
      mu (1/m) 0 = 4*x/9 ∧ ∀ t ∈ Icc (0:ℝ) (1/m), 4*x/9 ≤ mu t 0 := fun mu al h le => by
    refine b mu al h ?_
    rwa [show G = Phi (gstep (Astep (m+1))) from rfl, e _ ((h.simplex _ ⟨T0, le_rfl⟩).1 0), uG_eq e] at le
  refine ⟨a', b', by rw [show G = Phi (gstep (Astep (m+1))) from rfl, uG_eq e]; exact c,
    fun k0 ek y ly mu al h le t ht => ?_⟩
  have x0 : 0 < x := by linarith
  exact gap x0 ek ly (by linarith) ((b' mu al h le).2 t ht)

theorem smooth_control {m M : ℕ} (m0 : 0 < m) : SmoothControl m M := by
  intro x x4 x1 mu0 p0 s0 hx
  have A0 : 0 < Asm (m+1) := by
    have := Asm_ge (d := m+1) (by omega); linarith
  have e : ∀ y, 0 ≤ y → Phi (gsm (Asm (m+1))) y = Gsm (Asm (m+1)) y := fun y _ => (Gsm_integral A0).symm
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  have T0 : (0:ℝ) ≤ 1/m := by positivity
  intro G
  obtain ⟨a, ⟨w, w44, b⟩, c⟩ := plan_smooth m0 x4 x1 p0 s0 hx
  have a' : IsLeast (costsG G (1/m) mu0) (uG G x) := by
    rw [costs_eq e T0, uG_eq e]; exact a
  have b' : ∀ mu al, AdmD (1/m) mu0 mu al → runD (1/m) mu al + G (mu (1/m) 0) ≤ uG G x →
      mu (1/m) 0 = w ∧ ∀ t ∈ Icc (0:ℝ) (1/m), w ≤ mu t 0 := fun mu al h le => by
    refine b mu al h ?_
    rwa [show G = Phi (gsm (Asm (m+1))) from rfl, e _ ((h.simplex _ ⟨T0, le_rfl⟩).1 0), uG_eq e] at le
  refine ⟨a', ⟨w, w44, b'⟩, by rw [show G = Phi (gsm (Asm (m+1))) from rfl, uG_eq e]; exact c,
    fun k0 ek y ly mu al h le t ht => ?_⟩
  have x0 : 0 < x := by linarith
  exact gap x0 ek ly w44 ((b' mu al h le).2 t ht)

/-- **The theorem.** d = m+1 >= 2 states, N = M+1 players, step cost or smooth cost. -/
theorem main (m M : ℕ) (m0 : 0 < m) :
    (4 * Astep (m+1) ≤ M → GameStatement m M (gstep (Astep (m+1))) ∧ StepControl m M) ∧
    (8 * Asm (m+1) ≤ M → GameStatement m M (gsm (Asm (m+1))) ∧ SmoothControl m M) := by
  have d2 : 2 ≤ m+1 := by omega
  have cast : (1:ℝ)/((m+1 : ℕ):ℝ) = 1/((m:ℝ)+1) := by push_cast; rfl
  have b := beta_d d2
  rw [cast] at b
  refine ⟨fun hM => ⟨?_, step_control m0⟩, fun hM => ⟨?_, smooth_control m0⟩⟩
  · refine game m0 (data_step b.1 b.2 (by linarith [Astep_ge d2])) (fun lam p h n nM s hs => ?_)
    rw [← cast] at h
    exact values_step d2 hM h n nM s hs
  · refine game m0 (data_sm b.1 b.2 (by linarith [Asm_ge d2])) (fun lam p h n nM s hs => ?_)
    rw [← cast] at h
    exact values_smooth d2 hM h n nM s hs

end MZ

#print axioms MZ.main
