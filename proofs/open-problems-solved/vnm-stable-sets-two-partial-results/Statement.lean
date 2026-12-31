import KAll
import AStarN
/-! The two theorems of this folder, restated with imputation, domination and stable set written out
here, so that they can be read without the other files. `near_equal` is the statement for six players,
`astar` and `astar_finite` are the statement for five or more players, and `ex_stable` is an example
that meets the hypotheses of `near_equal`. -/
open Finset
namespace VNMStable

variable {n : ℕ}

/-- Imputation of a zero-normalised game. -/
def Imp (v : Finset (Fin n) → ℝ) (x : Fin n → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ ∑ i, x i = v univ

def Dom (v : Finset (Fin n) → ℝ) (x y : Fin n → ℝ) : Prop :=
  ∃ S : Finset (Fin n), S.Nonempty ∧ (∀ i ∈ S, y i < x i) ∧ ∑ i ∈ S, x i ≤ v S

/-- Internal and external stability in the usual two clauses. -/
def Stab (v : Finset (Fin n) → ℝ) (K : Set (Fin n → ℝ)) : Prop :=
  (∀ x ∈ K, Imp v x) ∧ (∀ x ∈ K, ∀ y ∈ K, ¬ Dom v x y) ∧
    (∀ y, Imp v y → y ∉ K → ∃ x ∈ K, Dom v x y)

lemma bridge (v : Finset (Fin n) → ℝ) (z : ∀ i, v {i} = 0) (K) (h : VNM.IsStable v K) : Stab v K := by
  have imp : ∀ x, x ∈ VNM.imputations v ↔ Imp v x := by
    intro x
    simp only [VNM.imputations, Set.mem_ofPred_eq, Imp, z]
    exact and_comm
  have dom : ∀ x y, VNM.Dominates v x y ↔ Dom v x y := by
    intro x y
    exact ⟨fun ⟨S, a, b, c⟩ => ⟨S, a, c, b⟩, fun ⟨S, a, b, c⟩ => ⟨S, a, c, b⟩⟩
  refine ⟨fun x hx => (imp x).1 (h.1 hx), fun x hx y hy d => ?_, fun y hy no => ?_⟩
  · exact (h.2 y (h.1 hy)).1 hy ⟨x, hx, (dom x y).2 d⟩
  · by_contra c
    exact no ((h.2 y ((imp y).2 hy)).2 fun ⟨x, hx, d⟩ => c ⟨x, hx, (dom x y).1 d⟩)

theorem near_equal (v : Finset (Fin 6) → ℝ) (a b ε : ℝ)
    (zero : ∀ i, v {i} = 0)
    (sa : ∀ S T : Finset (Fin 6), Disjoint S T → v S + v T ≤ v (S ∪ T))
    (cs : ∀ S : Finset (Fin 6), v S + v Sᶜ = v univ) (one : v univ = 1)
    (pairs : ∀ S : Finset (Fin 6), S.card = 2 → |v S - a| ≤ ε)
    (triples : ∀ S : Finset (Fin 6), S.card = 3 → |v S - b| ≤ ε ∨ |v S - (1 - b)| ≤ ε)
    (a0 : 0 < a) (a15 : a ≤ 1 / 15) (e : ε ≤ a / 30) (be : b + ε ≤ 1 / 2) :
    ∃ K, Stab v K := by
  obtain ⟨K, h⟩ := VNM.ThmK.near_equal6 (v := v) (a := a) (b := b) (ε := ε)
    ⟨zero, sa, cs, one, pairs, triples⟩ a0 a15 e be
  exact ⟨K, bridge v zero K h⟩

/-- Example in fortieths: a = 1/20, b = 3/40 = 3a/2, triples with player 0 strong. -/
def c (S : Finset (Fin 6)) : ℕ :=
  if S.card ≤ 1 then 0 else if S.card = 2 then 2 else
  if S.card = 3 then (if (0 : Fin 6) ∈ S then 37 else 3) else if S.card = 4 then 38 else 40
noncomputable def ex (S : Finset (Fin 6)) : ℝ := (c S : ℝ) / 40

set_option maxRecDepth 100000 in
lemma c_sa : ∀ S T : Finset (Fin 6), Disjoint S T → c S + c T ≤ c (S ∪ T) := by decide
set_option maxRecDepth 100000 in
lemma c_cs : ∀ S : Finset (Fin 6), c S + c Sᶜ = c univ := by decide

theorem ex_stable : ∃ K, Stab ex K := by
  have u : c univ = 40 := by decide
  refine near_equal ex (1/20) (3/40) 0 (fun i => ?_) (fun S T d => ?_) (fun S => ?_) ?_
    (fun S k => ?_) (fun S k => ?_) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have : c {i} = 0 := by simp [c]
    simp [ex, this]
  · have : (c S : ℝ) + c T ≤ c (S ∪ T) := by exact_mod_cast c_sa S T d
    unfold ex; linarith
  · have : (c S : ℝ) + c Sᶜ = c univ := by exact_mod_cast c_cs S
    unfold ex; linarith
  · simp [ex, u]
  · have : c S = 2 := by simp [c, k]
    norm_num [ex, this]
  · by_cases h : (0 : Fin 6) ∈ S
    · have : c S = 37 := by simp [c, k, h]
      right; norm_num [ex, this]
    · have : c S = 3 := by simp [c, k, h]
      left; norm_num [ex, this]

theorem astar (hn : 5 ≤ n) (v : Finset (Fin n) → ℝ)
    (cs : ∀ S : Finset (Fin n), v S + v Sᶜ = v univ)
    (zero : ∀ i, v {i} = 0) (all : v univ = ((n : ℝ) - 1) ^ 2)
    (near : ∀ S : Finset (Fin n), 2 ≤ S.card → S.card + 2 ≤ n →
      |v S - S.card * ((n : ℝ) - 1) ^ 2 / n| < (1 : ℝ) / (n : ℝ)) : Stab v (VNM.AStarN.A n) :=
  bridge v zero _ (VNM.AStarN.stable_near_symmetric hn v cs zero all near)

theorem astar_finite (n : ℕ) : (VNM.AStarN.A n).Finite := by
  refine ((Set.finite_range (VNM.AStarN.P (n := n))).union
    (Set.finite_range (fun t : Fin n × Fin n × Fin n => VNM.AStarN.Q t.1 t.2.1 t.2.2))).subset ?_
  rintro x (⟨i, rfl⟩ | ⟨i, j, k, -, -, -, rfl⟩)
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨(i, j, k), rfl⟩

/-- The symmetric game is superadditive and meets the hypotheses (n = 7). -/
example : Stab (VNM.AStarN.member 7) (VNM.AStarN.A 7) := by
  have h := VNM.AStarN.member_stable (n := 7) (by norm_num)
  exact bridge _ (fun i => by simp [VNM.AStarN.member]) _ h.2

end VNMStable
