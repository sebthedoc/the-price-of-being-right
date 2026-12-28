import Mathlib

/-!
Imamura and Kawase, "Efficient and strategy-proof mechanism under general constraints",
Theoretical Economics 20 (2025), 481-509. Theorem 2 (p.491), about Algorithm 2 (p.491), is
formalised in general form and refuted by an explicit market. The repair by an augmentation
property is proved for Pareto efficiency. See NOTES.md.
-/

namespace D13

open Finset

/- p.485: "A market is a tuple (I, S, (≻_i), (F_s), ω). I = {1,...,n} is a finite set of students,
and S is a finite set of schools. Each student i has a strict preference ≻_i over S ∪ {∅}".
`Option S` is S ∪ {∅}; a strict preference on a finite set is an injective rank (higher is better).
F_s is the family of sets of students school s can accept. `sstar` and `q` are the data of
Theorem 2. No endowments: ω(i) = ∅ (p.485). -/
structure Market (I S : Type) where
  F : S → Finset (Finset I)
  sstar : S
  q : S → ℕ
  rank : I → Option S → ℕ

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]

/- p.485: "A matching μ is a subset of I × S such that each student i appears at most in one pair",
equivalently a map from students to S ∪ {∅}. -/
abbrev Matching (I S : Type) := I → Option S

/-- p.485: μ(s), the set of students assigned to s. -/
def assigned (μ : Matching I S) (s : S) : Finset I := univ.filter (fun i => μ i = some s)

/- p.485: "A matching is called feasible if μ(s) ∈ F_s for all s ∈ S." -/
def Feasible (M : Market I S) (μ : Matching I S) : Prop := ∀ s, assigned μ s ∈ M.F s

/- p.486: "A family of subsets F ⊆ 2^E is called accessible if for any X ∈ F \ {∅}, there exists
e ∈ X such that X \ {e} ∈ F." -/
def Accessible (F : Finset (Finset I)) : Prop := ∀ X ∈ F, X ≠ ∅ → ∃ e ∈ X, X.erase e ∈ F

/- The hypotheses of Theorem 2 (p.491): "one school s* has an accessible constraint F_{s*} and each
of the other schools s has a capacity constraint F_s = {X ⊆ I : |X| ≤ q_s}". `empty_mem` is the
standing assumption that the (empty) endowment matching is feasible (p.485). -/
structure Assumptions (M : Market I S) : Prop where
  strict : ∀ i, Function.Injective (M.rank i)
  accessible : Accessible (M.F M.sstar)
  empty_mem : ∅ ∈ M.F M.sstar
  capacity : ∀ s, s ≠ M.sstar → M.F s = univ.filter (fun X => X.card ≤ M.q s)

/-- σ is an order of all students (p.488: the set of all permutations of the students). -/
def IsOrder (σ : List I) : Prop := σ.Nodup ∧ ∀ i, i ∈ σ

/-! ## Algorithm 2, p.491 -/

/- Line 3: μ^(k−1)(s*) ∪ {i} ∈ F_{s*}. -/
def Eligible (M : Market I S) (μ : Matching I S) (i : I) : Prop :=
  insert i (assigned μ M.sstar) ∈ M.F M.sstar

instance (M : Market I S) (μ : Matching I S) : DecidablePred (Eligible M μ) :=
  fun i => inferInstanceAs (Decidable (insert i _ ∈ _))

/- Lines 3-5: "if ∃i ∈ P such that ... then let i(k) be the first such an i according to the order
of σ; else pick the first i(k) ∈ P according to the order of σ". P is kept as a list in σ order. -/
def select (M : Market I S) (μ : Matching I S) (i₀ : I) (P : List I) : I :=
  (P.find? (fun i => decide (Eligible M μ i))).getD i₀

noncomputable instance (M : Market I S) (μ : Matching I S) : Decidable (Feasible M μ) :=
  Classical.dec _

/- Line 6: the options s ∈ S ∪ {∅} such that the matching with (i(k), s) added is feasible;
adding (i, ∅) is ignored (p.485). Line 6 prints `i` for `i(k)`. -/
noncomputable def options (M : Market I S) (μ : Matching I S) (i : I) : Finset (Option S) :=
  univ.filter (fun o => o = none ∨ Feasible M (Function.update μ i o))

lemma none_mem_options (M : Market I S) (μ : Matching I S) (i : I) : none ∈ options M μ i := by
  simp [options]

/- Line 6: the most preferred option (unique when preferences are strict). -/
noncomputable def choice (M : Market I S) (μ : Matching I S) (i : I) : Option S :=
  Classical.choose (exists_max_image (options M μ i) (M.rank i) ⟨none, none_mem_options M μ i⟩)

lemma choice_spec (M : Market I S) (μ : Matching I S) (i : I) :
    choice M μ i ∈ options M μ i ∧ ∀ o ∈ options M μ i, M.rank i o ≤ M.rank i (choice M μ i) :=
  Classical.choose_spec
    (exists_max_image (options M μ i) (M.rank i) ⟨none, none_mem_options M μ i⟩)

/- Lines 2-9: `k` remaining rounds, remaining students `P`, current matching `μ`. -/
noncomputable def run (M : Market I S) : ℕ → List I → Matching I S → Matching I S
  | 0, _, μ => μ
  | _ + 1, [], μ => μ
  | k + 1, a :: l, μ =>
    let i := select M μ a (a :: l)
    run M k ((a :: l).erase i) (Function.update μ i (choice M μ i))

/- Lines 1, 2 and 10: μ^(0) = ∅, P = I, |I| rounds. -/
noncomputable def algorithm2 (M : Market I S) (σ : List I) : Matching I S :=
  run M (Fintype.card I) σ (fun _ => none)

/-! ## Properties, p.487 -/

/- "μ' Pareto dominates μ if μ'(i) ⪰_i μ(i) for all i and μ'(i) ≻_i μ(i) for some i." -/
def Dominates (M : Market I S) (μ' μ : Matching I S) : Prop :=
  (∀ i, M.rank i (μ i) ≤ M.rank i (μ' i)) ∧ ∃ i, M.rank i (μ i) < M.rank i (μ' i)

/- "A feasible matching μ is called Pareto-efficient if there is no feasible matching that Pareto
dominates μ." -/
def ParetoEfficient (M : Market I S) (μ : Matching I S) : Prop :=
  Feasible M μ ∧ ¬ ∃ μ', Feasible M μ' ∧ Dominates M μ' μ

/- "individually rational if μ(i) ⪰_i μ_0(i) for all i", μ_0 = ∅. -/
def IndividuallyRational (M : Market I S) (μ : Matching I S) : Prop :=
  Feasible M μ ∧ ∀ i, M.rank i none ≤ M.rank i (μ i)

/- GSP: no nonempty group C and misreport makes every member weakly and one strictly better off. -/
def GroupStrategyProof (M : Market I S) (σ : List I) : Prop :=
  ¬ ∃ (C : Finset I) (r : I → Option S → ℕ), C.Nonempty ∧ (∀ i, Function.Injective (r i)) ∧
    (∀ i ∉ C, r i = M.rank i) ∧
    (∀ i ∈ C, M.rank i (algorithm2 M σ i) ≤ M.rank i (algorithm2 { M with rank := r } σ i)) ∧
    ∃ i ∈ C, M.rank i (algorithm2 M σ i) < M.rank i (algorithm2 { M with rank := r } σ i)

/- p.491: "Theorem 2. If one school s* has an accessible constraint F_{s*} and each of the other
schools s ∈ S \ {s*} has a capacity constraint ..., then Algorithm 2 satisfies PE, IR, and GSP." -/
def Theorem2 : Prop :=
  ∀ (I S : Type) [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (M : Market I S), Assumptions M → ∀ σ, IsOrder σ →
      ParetoEfficient M (algorithm2 M σ) ∧ IndividuallyRational M (algorithm2 M σ) ∧
        GroupStrategyProof M σ

/-- The Pareto efficiency part of Theorem 2 alone. -/
def Theorem2PE : Prop :=
  ∀ (I S : Type) [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (M : Market I S), Assumptions M → ∀ σ, IsOrder σ → ParetoEfficient M (algorithm2 M σ)

/-! ## The example

Students 0, 1, 2 stand for 1, 2, 3; school 0 is s*, school 1 is t.
F_{s*} = {∅, {1}, {2}, {2,3}, {1,2,3}}, q_t = 1, every student: s* ≻ ∅ ≻ t, σ = (1,2,3). -/

def Fstar : Finset (Finset (Fin 3)) := {∅, {0}, {1}, {1, 2}, {0, 1, 2}}

def pref : Option (Fin 2) → ℕ
  | none => 1
  | some 0 => 2
  | some 1 => 0

def ex : Market (Fin 3) (Fin 2) where
  F := ![Fstar, univ.filter (fun X => X.card ≤ 1)]
  sstar := 0
  q := ![0, 1]
  rank := fun _ => pref

def σ : List (Fin 3) := [0, 1, 2]

lemma ex_assumptions : Assumptions ex where
  strict := fun _ => by
    show Function.Injective pref
    unfold Function.Injective; decide
  accessible := by unfold Accessible; simp only [ex]; decide
  empty_mem := by simp only [ex]; decide
  capacity := by
    intro s hs
    fin_cases s
    · exact absurd rfl hs
    · rfl

lemma isOrder_σ : IsOrder σ := by unfold IsOrder σ; decide

lemma choice_eq {M : Market I S} (hM : ∀ i, Function.Injective (M.rank i)) {μ : Matching I S}
    {i : I} {o : Option S} (ho : o ∈ options M μ i)
    (hmax : ∀ o' ∈ options M μ i, M.rank i o' ≤ M.rank i o) : choice M μ i = o :=
  hM i (le_antisymm (hmax _ (choice_spec M μ i).1) ((choice_spec M μ i).2 o ho))

lemma feasible_ex (μ : Matching (Fin 3) (Fin 2)) :
    Feasible ex μ ↔ assigned μ 0 ∈ Fstar ∧ assigned μ 1 ∈
      (univ.filter (fun X : Finset (Fin 3) => X.card ≤ 1)) := by
  simp only [Feasible, ex, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

def m1 : Matching (Fin 3) (Fin 2) := ![some 0, none, none]

lemma choice1 : choice ex (fun _ => none) 0 = some 0 := by
  refine choice_eq ex_assumptions.strict (mem_filter.2 ⟨mem_univ _, Or.inr ((feasible_ex _).2 (by decide))⟩) ?_
  intro o _
  show pref o ≤ pref (some 0)
  rcases o with _ | s
  · decide
  · fin_cases s <;> decide

lemma choice_later (i : Fin 3) (hi : i = 1 ∨ i = 2) : choice ex m1 i = none := by
  refine choice_eq ex_assumptions.strict (none_mem_options _ _ _) ?_
  intro o ho
  rw [options, mem_filter] at ho
  show pref o ≤ pref none
  rcases ho.2 with h | h
  · rw [h]
  · have : o ≠ some 0 := by
      rintro rfl
      rw [feasible_ex] at h
      rcases hi with rfl | rfl <;> revert h <;> decide
    revert this; clear h ho; revert o; decide

lemma output : algorithm2 ex σ = m1 := by
  have u1 : Function.update (fun _ => none : Matching (Fin 3) (Fin 2)) 0 (some 0) = m1 := by decide
  have u2 : Function.update m1 1 none = m1 := by decide
  have u3 : Function.update m1 2 none = m1 := by decide
  have s1 : select ex (fun _ => none) 0 [0, 1, 2] = 0 := by decide
  have s2 : select ex m1 1 [1, 2] = 1 := by decide
  have s3 : select ex m1 2 [2] = 2 := by decide
  have e1 : ([0, 1, 2] : List (Fin 3)).erase 0 = [1, 2] := by decide
  have e2 : ([1, 2] : List (Fin 3)).erase 1 = [2] := by decide
  show run ex 3 [0, 1, 2] (fun _ => none) = m1
  simp only [run, s1, s2, s3, e1, e2, choice1, u1, u2, u3,
    choice_later 1 (Or.inl rfl), choice_later 2 (Or.inr rfl)]

/-- All three students at s*. -/
def better : Matching (Fin 3) (Fin 2) := fun _ => some 0

lemma better_feasible : Feasible ex better := (feasible_ex _).2 (by decide)

lemma better_dominates : Dominates ex better (algorithm2 ex σ) := by
  rw [output]
  refine ⟨fun i => ?_, 1, ?_⟩
  · show pref (m1 i) ≤ pref (better i)
    revert i; decide
  · show pref (m1 1) < pref (better 1)
    decide

lemma not_paretoEfficient : ¬ ParetoEfficient ex (algorithm2 ex σ) :=
  fun h => h.2 ⟨better, better_feasible, better_dominates⟩

/-- Even the Pareto efficiency part of Theorem 2 is false. -/
theorem theorem2PE_false : ¬ Theorem2PE := fun h =>
  not_paretoEfficient (h (Fin 3) (Fin 2) ex ex_assumptions σ isOrder_σ)

theorem theorem2_false : ¬ Theorem2 := fun h =>
  not_paretoEfficient (h (Fin 3) (Fin 2) ex ex_assumptions σ isOrder_σ).1

/-! ## Repair: augmentation inside feasible sets

This property is not in the paper. -/

/-- For feasible A strictly inside feasible B, some member of B \ A can join A alone. -/
def Augmentable (F : Finset (Finset I)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ⊂ B → ∃ e ∈ B, e ∉ A ∧ insert e A ∈ F

omit [Fintype S] in
lemma select_mem (M : Market I S) (μ : Matching I S) (a : I) (l : List I) :
    select M μ a (a :: l) ∈ a :: l := by
  unfold select
  cases h : (a :: l).find? (fun i => decide (Eligible M μ i)) with
  | none => simp
  | some b => exact List.mem_of_find?_eq_some h

omit [Fintype S] in
lemma select_eligible (M : Market I S) (μ : Matching I S) (a : I) (P : List I)
    (h : ∃ e ∈ P, Eligible M μ e) : Eligible M μ (select M μ a P) := by
  unfold select
  cases hf : P.find? (fun i => decide (Eligible M μ i)) with
  | none =>
    obtain ⟨e, he, hel⟩ := h
    exact absurd (decide_eq_true hel) (List.find?_eq_none.1 hf e he)
  | some b => simpa using List.find?_some hf

lemma choice_feasible (M : Market I S) (μ : Matching I S) (i : I) (hi : μ i = none)
    (hμ : Feasible M μ) : Feasible M (Function.update μ i (choice M μ i)) := by
  have h := (choice_spec M μ i).1
  rw [options, mem_filter] at h
  rcases h.2 with h | h
  · rw [h, ← hi, Function.update_eq_self]; exact hμ
  · exact h

lemma run_feasible (M : Market I S) (k : ℕ) :
    ∀ P μ, P.Nodup → (∀ i ∈ P, μ i = none) → Feasible M μ → Feasible M (run M k P μ) := by
  induction k with
  | zero => intro P μ _ _ h; simpa [run] using h
  | succ k ih =>
    intro P μ hP hnone hμ
    cases P with
    | nil => simpa [run] using hμ
    | cons a l =>
      simp only [run]
      refine ih _ _ (hP.erase _) (fun j hj => ?_)
        (choice_feasible M μ _ (hnone _ (select_mem ..)) hμ)
      rw [hP.mem_erase_iff] at hj
      rw [Function.update_of_ne hj.1]; exact hnone j hj.2

/- Students no longer in P keep their assignment. -/
lemma run_of_not_mem (M : Market I S) (k : ℕ) :
    ∀ P μ j, j ∉ P → run M k P μ j = μ j := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro P μ j hj
    cases P with
    | nil => rfl
    | cons a l =>
      simp only [run]
      rw [ih _ _ _ (fun h => hj (List.mem_of_mem_erase h)),
        Function.update_of_ne]
      rintro rfl
      exact hj (select_mem ..)

/- The main step: a feasible matching that everybody weakly prefers to the output, and that agrees
with the current matching on the students already served, agrees with the output. -/
lemma agree (M : Market I S) (hM : Assumptions M) (haug : Augmentable (M.F M.sstar))
    (μ' : Matching I S) (hμ' : Feasible M μ') (k : ℕ) :
    ∀ P μ, P.length = k → P.Nodup → (∀ i ∈ P, μ i = none) → Feasible M μ →
      (∀ i ∉ P, μ' i = μ i) → (∀ i, M.rank i (run M k P μ i) ≤ M.rank i (μ' i)) →
      ∀ i, μ' i = run M k P μ i := by
  induction k with
  | zero =>
    intro P μ hlen _ _ _ hag _ i
    rw [List.length_eq_zero_iff] at hlen
    simpa [run, hlen] using hag i (by simp [hlen])
  | succ k ih =>
    intro P μ hlen hP hnone hμ hag hdom
    cases P with
    | nil => simp at hlen
    | cons a l =>
      simp only [run] at hdom ⊢
      set i := select M μ a (a :: l) with hi
      have hiP : i ∈ a :: l := select_mem ..
      have hfin : run M k ((a :: l).erase i) (Function.update μ i (choice M μ i)) i
          = choice M μ i := by
        rw [run_of_not_mem _ _ _ _ _ hP.not_mem_erase, Function.update_self]
      -- students served earlier at a school are also there under μ'
      have hsub : ∀ s, assigned μ s ⊆ (assigned μ' s).erase i := by
        intro s j hj
        simp only [assigned, mem_filter, mem_univ, true_and] at hj
        have hjP : j ∉ a :: l := fun h => by rw [hnone j h] at hj; exact absurd hj (by simp)
        rw [mem_erase]
        refine ⟨fun h => hjP (h ▸ hiP), ?_⟩
        simp only [assigned, mem_filter, mem_univ, true_and]
        rw [hag j hjP, hj]
      have key : μ' i = choice M μ i := by
        by_contra hne
        have hlt : M.rank i (choice M μ i) < M.rank i (μ' i) :=
          lt_of_le_of_ne (hfin ▸ hdom i) (fun h => hne (hM.strict i h).symm)
        have hopt : μ' i ∈ options M μ i := by
          rw [options, mem_filter]
          refine ⟨mem_univ _, ?_⟩
          cases ho : μ' i with
          | none => exact Or.inl rfl
          | some s =>
            right
            intro s'
            have hi' : i ∈ assigned μ' s := by simp [assigned, ho]
            have hupd : assigned (Function.update μ i (some s)) s' =
                if s' = s then insert i (assigned μ s') else assigned μ s' := by
              ext j
              by_cases hji : j = i
              · subst hji
                by_cases hs : s' = s
                · simp [assigned, hs]
                · simp [assigned, hs, Ne.symm hs, hnone _ hiP]
              · split <;> simp [assigned, hji]
            rw [hupd]
            split
            case isFalse => exact hμ s'
            case isTrue hs =>
              subst hs
              by_cases hstar : s' = M.sstar
              · subst hstar
                have hss : assigned μ M.sstar ⊂ assigned μ' M.sstar :=
                  (ssubset_iff_of_subset ((hsub _).trans (erase_subset _ _))).2
                    ⟨i, hi', by simp [assigned, hnone i hiP]⟩
                obtain ⟨e, heB, heA, he⟩ := haug _ (hμ _) _ (hμ' _) hss
                have heP : e ∈ a :: l := by
                  by_contra h
                  apply heA
                  simp only [assigned, mem_filter, mem_univ, true_and] at heB ⊢
                  rw [← hag e h]; exact heB
                exact select_eligible M μ a _ ⟨e, heP, he⟩
              · have h := hμ' s'
                rw [hM.capacity s' hstar, mem_filter] at h ⊢
                refine ⟨mem_univ _, ?_⟩
                calc (insert i (assigned μ s')).card
                    ≤ (assigned μ' s').card :=
                      card_le_card (insert_subset hi' ((hsub _).trans (erase_subset _ _)))
                  _ ≤ M.q s' := h.2
        exact absurd ((choice_spec M μ i).2 _ hopt) (not_le.2 hlt)
      refine ih _ _ ?_ (hP.erase _) (fun j hj => ?_)
        (choice_feasible M μ i (hnone _ hiP) hμ) (fun j hj => ?_) hdom
      · rw [List.length_erase_of_mem hiP, hlen]; rfl
      · rw [hP.mem_erase_iff] at hj
        rw [Function.update_of_ne hj.1]; exact hnone j hj.2
      · by_cases h : j = i
        · subst h; rw [Function.update_self]; exact key
        · rw [Function.update_of_ne h]
          exact hag j (fun hjP => hj (hP.mem_erase_iff.2 ⟨h, hjP⟩))

/-- With the augmentation property added to the hypotheses, Algorithm 2 is Pareto efficient. -/
theorem repair_paretoEfficient (M : Market I S) (hM : Assumptions M)
    (haug : Augmentable (M.F M.sstar)) (σ : List I) (hσ : IsOrder σ) :
    ParetoEfficient M (algorithm2 M σ) := by
  have hempty : Feasible M (fun _ => none) := by
    intro s
    have h : assigned (fun _ => none : Matching I S) s = ∅ := by simp [assigned]
    rw [h]
    by_cases hs : s = M.sstar
    · rw [hs]; exact hM.empty_mem
    · rw [hM.capacity s hs]; simp
  have hlen : σ.length = Fintype.card I := by
    rw [← List.toFinset_card_of_nodup hσ.1, ← card_univ]
    congr 1
    ext i; simp [hσ.2 i]
  refine ⟨run_feasible M _ _ _ hσ.1 (fun _ _ => rfl) hempty, ?_⟩
  rintro ⟨μ', hμ', hdom, i, hi⟩
  have h := agree M hM haug μ' hμ' (Fintype.card I) σ (fun _ => none) hlen hσ.1
    (fun _ _ => rfl) hempty (fun j hj => absurd (hσ.2 j) hj) hdom i
  rw [h] at hi
  exact lt_irrefl _ hi

/-- The example does not have the augmentation property. -/
lemma ex_not_augmentable : ¬ Augmentable (ex.F ex.sstar) := by
  unfold Augmentable; simp only [ex]; decide

end D13

#print axioms D13.theorem2PE_false
#print axioms D13.theorem2_false
#print axioms D13.repair_paretoEfficient
