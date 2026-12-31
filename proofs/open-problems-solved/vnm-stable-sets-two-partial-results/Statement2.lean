import IIIb
import M5ArmCor
import M5AnyEx
/-! The later results of this folder (six players: small two-player coalitions, middle values) restated with
imputation, domination and stable set written out here, with examples that meet the hypotheses:
`small_pairs`, `ex_small`, `six_middle`, `ex_middle` and `ex_five` (a member of the five-player theorem of `M5Any.lean`).
The example for `six_middle` is the game of `VNM.Arm.game6_solvable`. -/
open Finset
namespace VNMStable2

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

/-! ### Small two-player coalitions -/

theorem small_pairs (v : Finset (Fin 6) → ℝ) (β : ℝ)
    (zero : ∀ i, v {i} = 0)
    (sa : ∀ S T : Finset (Fin 6), Disjoint S T → v S + v T ≤ v (S ∪ T))
    (cs : ∀ S : Finset (Fin 6), v S + v Sᶜ = v univ) (one : v univ = 1)
    (pairs : ∀ i j : Fin 6, i ≠ j → v {i, j} ≤ 1 / 12)
    (tri : ∀ S : Finset (Fin 6), S.card = 3 → v S ≤ β ∨ 1 - β ≤ v S)
    (b6 : β < 1 / 6)
    (nd : ¬ ∀ i j : Fin 6, i ≠ j →
      (univ.filter fun t => t ≠ i ∧ t ≠ j ∧ 1 - β ≤ v {i, j, t}).card = 2) :
    ∃ K, Stab v K := by
  classical
  have H : VNM.SmallPairs.Small v β := ⟨zero, sa, cs, one, pairs, tri, b6⟩
  have nD : ¬ VNM.LargeNear.Design v := by
    intro D
    apply nd
    intro i j ij
    have h := D i j ij
    unfold VNM.LargeNear.sdeg at h
    refine Eq.trans (congrArg Finset.card ?_) h
    ext t
    simp only [mem_filter, mem_univ, true_and]
    revert t
    intro t
    refine and_congr_right fun ti => and_congr_right fun tj => ?_
    have c : ({i, j, t} : Finset (Fin 6)).card = 3 := by
      rw [card_insert_of_notMem, card_pair (Ne.symm tj)]
      simp [ij, Ne.symm ti]
    unfold VNM.LargeNear.St
    constructor
    · intro hb; left; linarith
    · intro hs
      rcases tri _ c with h1 | h1
      · rcases hs with h2 | ⟨h2, _⟩ <;> linarith
      · exact h1
  obtain ⟨K, h⟩ := VNM.SmallPairs.small_pairs H nD
  exact ⟨K, bridge v zero K h⟩

/-- Example in twentieths: pairs 1/20, triples with player 0 weak (1/10), the others strong (9/10). -/
def c (S : Finset (Fin 6)) : ℕ :=
  if S.card ≤ 1 then 0 else if S.card = 2 then 1 else
  if S.card = 3 then (if (0 : Fin 6) ∈ S then 2 else 18) else if S.card = 4 then 19 else 20
noncomputable def ex (S : Finset (Fin 6)) : ℝ := (c S : ℝ) / 20

set_option maxRecDepth 100000 in
lemma c_sa : ∀ S T : Finset (Fin 6), Disjoint S T → c S + c T ≤ c (S ∪ T) := by decide
set_option maxRecDepth 100000 in
lemma c_cs : ∀ S : Finset (Fin 6), c S + c Sᶜ = c univ := by decide

theorem ex_small : ∃ K, Stab ex K := by
  have u : c univ = 20 := by decide
  refine small_pairs ex (1/10) (fun i => ?_) (fun S T d => ?_) (fun S => ?_) ?_
    (fun i j ij => ?_) (fun S k => ?_) (by norm_num) (fun h => ?_)
  · have : c {i} = 0 := by simp [c]
    simp [ex, this]
  · have : (c S : ℝ) + c T ≤ c (S ∪ T) := by exact_mod_cast c_sa S T d
    unfold ex; linarith
  · have : (c S : ℝ) + c Sᶜ = c univ := by exact_mod_cast c_cs S
    unfold ex; linarith
  · simp [ex, u]
  · have : c {i, j} = 1 := by simp [c, card_pair ij]
    norm_num [ex, this]
  · by_cases h : (0 : Fin 6) ∈ S
    · have : c S = 2 := by simp [c, k, h]
      left; norm_num [ex, this]
    · have : c S = 18 := by simp [c, k, h]
      right; norm_num [ex, this]
  · have h01 := h 0 1 (by decide)
    have e : (univ.filter fun t : Fin 6 => t ≠ 0 ∧ t ≠ 1 ∧ 1 - (1/10 : ℝ) ≤ ex {0, 1, t}) = ∅ := by
      rw [filter_eq_empty_iff]
      rintro t - ⟨t0, t1, ht⟩
      have k : ({0, 1, t} : Finset (Fin 6)).card = 3 := by
        rw [card_insert_of_notMem, card_pair (Ne.symm t1)]
        simp [Ne.symm t0]
      have : c {0, 1, t} = 2 := by
        unfold c; rw [k]; simp
      rw [ex, this] at ht
      norm_num at ht
    rw [e] at h01
    simp at h01

/-! ### Six players, middle values -/

/-- `f k` of the site text: `i` is the player left out. -/
noncomputable def fk (v : Finset (Fin 6) → ℝ) (i k : Fin 6) : ℝ :=
  (∑ j ∈ (univ.erase k).erase i, v {k, j} - 1) / 3

theorem six_middle (v : Finset (Fin 6) → ℝ)
    (zero : ∀ i, v {i} = 0)
    (sa : ∀ S T : Finset (Fin 6), Disjoint S T → v S + v T ≤ v (S ∪ T))
    (cs : ∀ S : Finset (Fin 6), v S + v Sᶜ = v univ) (one : v univ = 1)
    (pairs : ∀ a b : Fin 6, a ≠ b → 28 / 100 ≤ v {a, b} ∧ v {a, b} ≤ 35 / 100)
    (tri : ∀ S : Finset (Fin 6), S.card = 3 → 45 / 100 ≤ v S ∧ v S ≤ 55 / 100)
    (i : Fin 6)
    (high : ∀ k, k ≠ i →
      (∀ p q, [i, k, p, q].Nodup → v {k, p, q} ≤ v {k, p} + v {k, q} - fk v i k) ∨
      (∃ a b, [i, k, a, b].Nodup ∧ v {k, a} + v {k, b} - fk v i k < v {k, a, b} ∧
        ∀ p q, [i, k, p, q].Nodup → ({k, p, q} : Finset (Fin 6)) ≠ {k, a, b} →
          v {k, p, q} ≤ v {k, p} + v {k, q}
            - (3 * fk v i k - (v {k, a} + v {k, b} - v {k, a, b})) / 2))
    (h1 : ∀ p q, [i, p, q].Nodup → v {p, q} ≤ v {i, p} + fk v i q) :
    ∃ K, Stab v K := by
  classical
  set e := Fin.succAboveEmb i with he
  have ne : ∀ x : Fin 5, e x ≠ i := fun x => Fin.succAbove_ne i x
  have inj : ∀ x y : Fin 5, x ≠ y → e x ≠ e y := fun x y h c => h (e.injective c)
  have w2 : ∀ x y : Fin 5, VNM.M5.w (VNM.Arm.sub5 v i) x y = v {e x, e y} := by
    intro x y; simp [VNM.M5.w, VNM.Arm.sub5, map_insert, he]
  have s3 : ∀ x y z : Fin 5, VNM.Arm.sub5 v i {x, y, z} = v {e x, e y, e z} := by
    intro x y z; simp [VNM.Arm.sub5, map_insert, he]
  have er : ∀ k : Fin 5, (univ.erase k).map e = (univ.erase (e k)).erase i := by
    intro k
    ext j
    simp only [mem_map, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨ne x, inj _ _ hx⟩
    · rintro ⟨ji, jk⟩
      obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq ji
      exact ⟨x, fun c => jk (by rw [← c, ← hx]; rfl), hx⟩
  have ef : ∀ k : Fin 5, VNM.M5.f (VNM.Arm.sub5 v i) k = fk v i (e k) := by
    intro k
    unfold VNM.M5.f fk
    rw [← er k, sum_map]
    congr 2
    exact sum_congr rfl fun l _ => w2 k l
  have nd3 : ∀ k x y : Fin 5, [k, x, y].Nodup → [i, e k, e x, e y].Nodup := by
    intro k x y n
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true] at n ⊢
    obtain ⟨⟨kx, ky⟩, xy⟩ := n
    exact ⟨⟨(ne k).symm, (ne x).symm, (ne y).symm⟩, ⟨inj _ _ kx, inj _ _ ky⟩, inj _ _ xy⟩
  have m3 : ∀ x y z : Fin 5, ({x, y, z} : Finset (Fin 5)).map e = {e x, e y, e z} := by
    intro x y z; simp [map_insert]
  -- choose the high coalition of every bad player
  let good : Fin 5 → Prop := fun k => ∀ p q, [i, e k, p, q].Nodup →
    v {e k, p, q} ≤ v {e k, p} + v {e k, q} - fk v i (e k)
  have ch : ∀ k : Fin 5, ∃ a b : Fin 5, ¬ good k → [k, a, b].Nodup ∧
      v {e k, e a} + v {e k, e b} - fk v i (e k) < v {e k, e a, e b} ∧
      ∀ p q, [i, e k, p, q].Nodup → ({e k, p, q} : Finset (Fin 6)) ≠ {e k, e a, e b} →
        v {e k, p, q} ≤ v {e k, p} + v {e k, q}
          - (3 * fk v i (e k) - (v {e k, e a} + v {e k, e b} - v {e k, e a, e b})) / 2 := by
    intro k
    by_cases g : good k
    · exact ⟨k, k, fun h => absurd g h⟩
    rcases high (e k) (ne k) with h | ⟨a', b', n, lt, rest⟩
    · exact absurd h g
    have n' := n
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true] at n'
    obtain ⟨⟨-, ia, ib⟩, ⟨ka, kb⟩, ab⟩ := n'
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (Ne.symm ia)
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq (Ne.symm ib)
    have ha' : e a = a' := ha
    have hb' : e b = b' := hb
    subst ha' hb'
    refine ⟨a, b, fun _ => ⟨?_, lt, rest⟩⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨fun c => ka (by rw [c]), fun c => kb (by rw [c])⟩, fun c => ab (by rw [c])⟩
  choose a b hab using ch
  let A : VNM.Arm.Arms := ⟨univ.filter fun k => ¬ good k, a, b⟩
  have mem : ∀ k, k ∈ A.B ↔ ¬ good k := fun k => by simp [A]
  have es1 : ∀ k, VNM.Arm.s1 (VNM.Arm.sub5 v i) A k
      = (3 * fk v i (e k) - (v {e k, e (a k)} + v {e k, e (b k)} - v {e k, e (a k), e (b k)})) / 2 := by
    intro k
    simp only [VNM.Arm.s1, VNM.Arm.s2, ef, w2, s3, A]
  obtain ⟨K, h⟩ := VNM.Arm.six_player_arm zero sa cs one pairs tri i A
    (fun k hk x y n => by
      have g : good k := not_not.1 (fun c => hk ((mem k).2 c))
      rw [s3, w2, w2, ef]
      exact g _ _ (nd3 _ _ _ n))
    (fun k hk => by
      obtain ⟨n, lt, rest⟩ := hab k ((mem k).1 hk)
      refine ⟨n, ?_, fun p q npq hne => ?_⟩
      · change VNM.M5.w _ k (a k) + VNM.M5.w _ k (b k) - _ < VNM.Arm.sub5 v i {k, a k, b k}
        rw [s3, w2, w2, ef]; exact lt
      · rw [s3, w2, w2, es1]
        refine rest _ _ (nd3 _ _ _ npq) (fun c => hne ?_)
        rw [← m3, ← m3] at c
        exact map_injective e c)
    (fun p q pq => by
      have n : [i, e p, e q].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, not_false_eq_true]
        exact ⟨⟨(ne p).symm, (ne q).symm⟩, inj _ _ pq⟩
      have em : VNM.M5.m (VNM.Arm.sub5 v i) p = v {i, e p} := by
        have c := cs {i, e p}
        have u : (univ.erase p).map e = ({i, e p} : Finset (Fin 6))ᶜ := by
          rw [er]; ext j; simp [and_comm]
        unfold VNM.M5.m VNM.Arm.sub5
        rw [← he, u]; linarith
      rw [w2, em, ef]; exact h1 _ _ n)
  exact ⟨K, bridge v zero K h⟩

/-- A game of the middle region with three players who each have one high coalition. -/
theorem ex_middle : ∃ K, Stab VNM.Arm.game6 K := by
  obtain ⟨K, h⟩ := VNM.Arm.game6_solvable
  exact ⟨K, bridge _ (fun i => by simp [VNM.Arm.game6]) _ h⟩

/-- Five players, any signs of `f`: the member game with `f 0 < 0 < f 1`. -/
theorem ex_five : (∃ K, Stab VNM.M5Q.mixed K) ∧ VNM.M5.f VNM.M5Q.mixed 0 < 0 ∧
    0 < VNM.M5.f VNM.M5Q.mixed 1 := by
  obtain ⟨K, h⟩ := VNM.M5Q.mixed_solvable
  exact ⟨⟨K, bridge _ (fun i => by simp [VNM.M5Q.mixed]) _ h⟩, VNM.M5Q.mixed_signs⟩

end VNMStable2
#print axioms VNMStable2.small_pairs
#print axioms VNMStable2.ex_small
#print axioms VNMStable2.six_middle
#print axioms VNMStable2.ex_middle
#print axioms VNMStable2.ex_five
#print axioms VNM.SmallPairs.small_pairs
#print axioms VNM.Arm.stableArm
#print axioms VNM.Arm.six_player_arm
#print axioms VNM.Arm.game6_solvable
#print axioms VNM.M5Q.stableM5'
#print axioms VNM.M5Q.mixed_solvable
