import H5Six
/-! THEOREM-H5 and its six-player consequence restated with imputation, domination (through a nonempty
group) and stable set written out here, with games that meet the hypotheses, and the proof that the
earlier "middle values" conditions imply (H5). -/
set_option autoImplicit false
open Finset

namespace VNMStable3

variable {n : ℕ}

/-- Imputation of a zero-normalised game. -/
def Imp (v : Finset (Fin n) → ℝ) (x : Fin n → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ ∑ i, x i = v univ

def Dom (v : Finset (Fin n) → ℝ) (x y : Fin n → ℝ) : Prop :=
  ∃ S : Finset (Fin n), S.Nonempty ∧ (∀ i ∈ S, y i < x i) ∧ ∑ i ∈ S, x i ≤ v S

/-- Internal and external stability. -/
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

/-! ### Five players -/

theorem five (v : Finset (Fin 5) → ℝ) (v0 : v ∅ = 0) (zero : ∀ i, v {i} = 0) (one : v univ = 1)
    (_sa : ∀ S T : Finset (Fin 5), Disjoint S T → v S + v T ≤ v (S ∪ T))
    (pairs : ∀ S : Finset (Fin 5), S.card = 2 → 28 / 100 ≤ v S ∧ v S ≤ 35 / 100)
    (triples : ∀ S : Finset (Fin 5), S.card = 3 → 45 / 100 ≤ v S ∧ v S ≤ 55 / 100)
    (fours : ∀ S : Finset (Fin 5), S.card = 4 → 65 / 100 ≤ v S ∧ v S ≤ 72 / 100)
    (h5 : ∀ p q : Fin 5, p ≠ q → (∑ j ∈ univ \ {p, q}, v {p, q, j} - 1) / 2 ≤ v {p, q}) :
    ∃ K, Stab v K := by
  have H : VNM.Tops.Game v := by
    refine ⟨one, zero, fun S c => ?_, fun S c => ?_, fun S c => ?_, le_of_eq v0⟩
    · have := pairs S c; constructor <;> linarith [this.1, this.2]
    · have := triples S c; constructor <;> linarith [this.1, this.2]
    · have := fours S c; constructor <;> linarith [this.1, this.2]
  have h : VNM.Tops.H5 v := fun p q pq => h5 p q pq
  obtain ⟨K, hK⟩ := VNM.Tops.h5_stable H h
  exact ⟨K, bridge v zero K hK⟩

/-- A five-player game meeting every hypothesis: pairs .3, triples .5 except {0,1,2} and {0,1,3}
at .55, four-player groups .7. -/
theorem five_example : ∃ K, Stab VNM.Tops.jv K := by
  have R := VNM.Tops.witnessJ.1
  refine five _ ?_ R.single R.univ R.sa (fun S c => ?_) (fun S c => ?_) (fun S c => ?_)
    (fun p q pq => VNM.Tops.witnessJ.2.1 p q pq)
  · have : VNM.Tops.jn ∅ = 0 := by decide
    simp [VNM.Tops.jv, this]
  · have := R.two S c; constructor <;> linarith [this.1, this.2]
  · have := R.three S c; constructor <;> linarith [this.1, this.2]
  · have := R.four S c; constructor <;> linarith [this.1, this.2]

/-! ### Six players -/

theorem six (v : Finset (Fin 6) → ℝ) (zero : ∀ i, v {i} = 0) (one : v univ = 1)
    (cs : ∀ S : Finset (Fin 6), v S + v Sᶜ = v univ)
    (pairs : ∀ S : Finset (Fin 6), S.card = 2 → 28 / 100 ≤ v S ∧ v S ≤ 35 / 100)
    (triples : ∀ S : Finset (Fin 6), S.card = 3 → 45 / 100 ≤ v S ∧ v S ≤ 55 / 100)
    (i : Fin 6)
    (h5 : ∀ p q, [i, p, q].Nodup →
      (∑ j ∈ ((univ.erase i).erase p).erase q, v {p, q, j} - 1) / 2 ≤ v {p, q}) :
    ∃ K, Stab v K ∧ ∀ x ∈ K, x i = 0 := by
  have cs' : ∀ T : Finset (Fin 6), v T + v Tᶜ = 1 := fun T => (cs T).trans one
  have ne : ∀ x : Fin 5, i.succAboveEmb x ≠ i := fun x => Fin.succAbove_ne i x
  have h : VNM.Tops.H5 (VNM.Six.rst v i) := by
    intro p q pq
    have inj : i.succAboveEmb p ≠ i.succAboveEmb q := fun c => pq (i.succAboveEmb.injective c)
    have nd : [i, i.succAboveEmb p, i.succAboveEmb q].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      exact ⟨⟨(ne p).symm, (ne q).symm⟩, inj⟩
    have key : ∀ i : Fin 6, ∀ p q : Fin 5, (univ \ {p, q}).map i.succAboveEmb
        = ((univ.erase i).erase (i.succAboveEmb p)).erase (i.succAboveEmb q) := by decide +kernel
    have s : ∑ j ∈ univ \ {p, q}, VNM.Six.rst v i {p, q, j}
        = ∑ j ∈ ((univ.erase i).erase (i.succAboveEmb p)).erase (i.succAboveEmb q),
            v {i.succAboveEmb p, i.succAboveEmb q, j} := by
      rw [← key i p q, sum_map]
      exact sum_congr rfl fun j _ => by simp [VNM.Six.rst, map_insert]
    have w : VNM.Six.rst v i {p, q} = v {i.succAboveEmb p, i.succAboveEmb q} := by
      simp [VNM.Six.rst, map_insert]
    unfold VNM.Tops.Pn
    rw [s, w]; exact h5 _ _ nd
  obtain ⟨W, hW⟩ := VNM.Six.h5_six cs' zero one
    (fun S c => by have := pairs S c; constructor <;> linarith [this.1, this.2])
    (fun S c => by have := triples S c; constructor <;> linarith [this.1, this.2]) i h
  refine ⟨_, bridge v zero _ hW, ?_⟩
  rintro x ⟨z, -, rfl⟩
  exact VNM.Six.lift6_self i z

/-- A six-player game meeting every hypothesis, superadditivity included: pairs .3, triples .5. -/
theorem six_example : (∀ S T : Finset (Fin 6), Disjoint S T →
    VNM.Six.wv S + VNM.Six.wv T ≤ VNM.Six.wv (S ∪ T)) ∧ ∃ K, Stab VNM.Six.wv K := by
  obtain ⟨cs, sa, zero, one, two, three⟩ := VNM.Six.witness
  obtain ⟨K, h⟩ := VNM.Six.h5_six_witness
  exact ⟨sa, K, bridge _ zero K h⟩

/-! ### The earlier "middle values" conditions imply (H5) -/

noncomputable def fk (v : Finset (Fin 6) → ℝ) (i k : Fin 6) : ℝ :=
  (∑ j ∈ (univ.erase k).erase i, v {k, j} - 1) / 3

theorem high_imp_h5 (v : Finset (Fin 6) → ℝ) (i : Fin 6)
    (high : ∀ k, k ≠ i →
      (∀ p q, [i, k, p, q].Nodup → v {k, p, q} ≤ v {k, p} + v {k, q} - fk v i k) ∨
      (∃ a b, [i, k, a, b].Nodup ∧ v {k, a} + v {k, b} - fk v i k < v {k, a, b} ∧
        ∀ p q, [i, k, p, q].Nodup → ({k, p, q} : Finset (Fin 6)) ≠ {k, a, b} →
          v {k, p, q} ≤ v {k, p} + v {k, q}
            - (3 * fk v i k - (v {k, a} + v {k, b} - v {k, a, b})) / 2))
    (p q : Fin 6) (n : [i, p, q].Nodup) :
    (∑ j ∈ ((univ.erase i).erase p).erase q, v {p, q, j} - 1) / 2 ≤ v {p, q} := by
  have n' := n
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at n'
  obtain ⟨⟨ip, iq⟩, pq⟩ := n'
  set S := ((univ.erase i).erase p).erase q with hS
  have mem : ∀ j, j ∈ S ↔ j ≠ q ∧ j ≠ p ∧ j ≠ i := fun j => by simp [hS]
  have nd : ∀ j ∈ S, [i, p, q, j].Nodup := by
    intro j hj
    obtain ⟨jq, jp, ji⟩ := (mem j).1 hj
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨ip, iq, Ne.symm ji⟩, ⟨pq, Ne.symm jp⟩, Ne.symm jq⟩
  have qm : q ∈ (univ.erase p).erase i := by simp [Ne.symm pq, Ne.symm iq]
  have S' : ((univ.erase p).erase i).erase q = S := by rw [hS, erase_right_comm (a := p) (b := i)]
  have cardS : S.card = 3 := by
    rw [hS, card_erase_of_mem, card_erase_of_mem, card_erase_of_mem]
    · rfl
    · simp
    · simp [Ne.symm ip]
    · simp [Ne.symm pq, Ne.symm iq]
  set f := fk v i p with hf
  have sw : ∑ j ∈ S, v {p, j} = 3 * f + 1 - v {p, q} := by
    have := add_sum_erase _ (fun j => v {p, j}) qm
    rw [S'] at this
    rw [hf]; unfold fk; linarith
  set e : Fin 6 → ℝ := fun j => v {p, q, j} - v {p, q} - v {p, j} + f with he
  have se : ∑ j ∈ S, e j = ∑ j ∈ S, v {p, q, j} - 2 * v {p, q} - 1 := by
    simp only [he, sum_add_distrib, sum_sub_distrib, sum_const, cardS, sw]
    ring
  suffices ∑ j ∈ S, e j ≤ 0 by rw [se] at this; linarith
  rcases high p (Ne.symm ip) with none | ⟨a, b, nab, lt, rest⟩
  · refine sum_nonpos fun j hj => ?_
    have := none q j (nd j hj)
    simp only [he]; linarith
  have nab' := nab
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at nab'
  obtain ⟨⟨-, ia, ib⟩, ⟨pa, pb⟩, ab⟩ := nab'
  set E := v {p, a, b} - v {p, a} - v {p, b} + f with hE
  have E0 : 0 < E := by rw [hE]; linarith
  have low : ∀ j ∈ S, ({p, q, j} : Finset (Fin 6)) ≠ {p, a, b} → e j ≤ -E / 2 := by
    intro j hj h
    have := rest q j (nd j hj) h
    simp only [he, hE]; linarith
  -- the case where `q` is one of the two partners of the high group, the other being `c`
  have one : ∀ c, c ≠ p → c ≠ i → c ≠ q → ({p, q, c} : Finset (Fin 6)) = {p, a, b} →
      e c = E → ∑ j ∈ S, e j ≤ 0 := by
    intro c cp ci cq set_eq ec
    have cS : c ∈ S := (mem c).2 ⟨cq, cp, ci⟩
    have rest' : ∀ j ∈ S.erase c, e j ≤ -E / 2 := by
      intro j hj
      obtain ⟨jc, jS⟩ := mem_erase.1 hj
      refine low j jS fun h => ?_
      obtain ⟨jq, jp, -⟩ := (mem j).1 jS
      have : j ∈ ({p, q, c} : Finset (Fin 6)) := by rw [set_eq, ← h]; simp
      simp [jp, jq, jc] at this
    have := sum_le_card_nsmul (S.erase c) e (-E / 2) rest'
    rw [card_erase_of_mem cS, cardS] at this
    rw [← add_sum_erase S e cS, ec]
    norm_num at this
    linarith
  by_cases qa : q = a
  · subst qa
    refine one b (Ne.symm pb) (Ne.symm ib) (Ne.symm ab) rfl ?_
    simp only [he, hE]
  by_cases qb : q = b
  · subst qb
    refine one a (Ne.symm pa) (Ne.symm ia) ab (by rw [pair_comm]) ?_
    have c : ({p, q, a} : Finset (Fin 6)) = {p, a, q} := by rw [pair_comm]
    simp only [he, hE, c]; ring
  refine sum_nonpos fun j hj => ?_
  refine (low j hj fun h => ?_).trans (by linarith)
  have : q ∈ ({p, a, b} : Finset (Fin 6)) := by rw [← h]; simp
  simp [Ne.symm pq, qa, qb] at this

end VNMStable3
#print axioms VNMStable3.five
#print axioms VNMStable3.five_example
#print axioms VNMStable3.six
#print axioms VNMStable3.six_example
#print axioms VNMStable3.high_imp_h5
