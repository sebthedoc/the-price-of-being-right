/- COUNTJOIN.lean: COUNT.lean joined with `Exit.Path.barrier_bound` (BARRIER.lean).
No hypothesis on the lattice solution remains. -/
import COUNT
import BARRIER

set_option linter.all false

namespace COUNT

open Set Real Finset Exit

lemma gS_eq : Exit.Path.gS = g2 := rfl

lemma bS_eq (t : ℝ) : Exit.Path.bS t = b t := by
  unfold Exit.Path.bS b; ring_nf

lemma YS_eq (t : ℝ) : Exit.Path.YS t = Yf t := by
  have e0 : a 0 / b 0 = 49 := by unfold a b; norm_num
  have ea : (14:ℝ)/(1+14*t/2) = a t := by unfold a; ring_nf
  unfold Exit.Path.YS Yf
  rw [e0, ea, bS_eq]

/-- the hypothesis of COUNT.lean holds for every M >= 10^4 -/
theorem bound_holds (M : ℕ) (hM : 10000 ≤ M) : Bound M := by
  refine bound_of_Yf fun n nM t ht h => ?_
  have up := (Exit.Path.barrier_bound M hM t ht.1 ht.2).1 n nM (by rwa [YS_eq])
  rw [bS_eq, gS_eq] at up
  exact up

/-- **The theorem without hypotheses.** m+1 >= 2 states, M+1 >= 10^6+1 players, horizon T = 3/m, at least
80% of the players in state 0 at the start. For every solution of the N-player Nash system: the law of the
configuration exists, every solution of the master equation is a probability, and with probability at
least 0.999 at least 37% of the players are in state 0 at time T. -/
theorem main_full (m : ℕ) (m0 : 0 < m) (M : ℕ) (hM : 1000000 ≤ M) (T : ℝ) (hT : T = 3/m)
    (v : Fin (M+1) → (Fin (M+1) → Fin (m+1)) → ℝ → ℝ) (hv : NashSysG g2 T v)
    (x0 : Fin (M+1) → Fin (m+1)) (hx0 : 4*(M+1) ≤ 5*lev x0) :
    (∃ p, (∀ x, p x 0 = if x = x0 then 1 else 0) ∧ Master T v p) ∧
    ∀ p, (∀ x, p x 0 = if x = x0 then 1 else 0) → Master T v p →
      (∀ x, ∀ τ ∈ Icc 0 T, 0 ≤ p x τ) ∧ (∑ x, p x T = 1) ∧
      999/1000 ≤ ∑ x ∈ univ.filter (fun x : Fin (M+1) → Fin (m+1) => (37/100) * ((M:ℝ)+1) ≤ (lev x : ℝ)), p x T :=
  main m m0 M hM (bound_holds M (by omega)) T hT v hv x0 hx0

end COUNT

#print axioms COUNT.bound_holds
#print axioms COUNT.main_full
