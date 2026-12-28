import Mathlib

/-! Theoretical Economics 20 (2025), 1155-1180, Theorem 2(i) (p. 1169): formalised statement and counterexample. -/

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-! # F4. Awaya, Krishna, "Commonality of information and commonality of beliefs",
pp. 1155-1180. Theorem 2(i), p. 1169. -/
namespace F4

/- p.1159: agents I = {1,…,I}, I ≥ 2; state θ ∈ {G, B} (here `true` = G, `false` = B, so G > B);
periods t = 1..T; binary signals (`false` = 0, `true` = 1). p.1162: a state of the world is
ω = (θ, x_1, …, x_T) with x_t the vector of the agents' signals. -/
abbrev Signal (I : ℕ) := Fin I → Bool
abbrev World (I T : ℕ) := Bool × (Fin T → Signal I)
/-- The conditional distributions P^θ of one period's signal vector (p.1160). -/
abbrev Dist (I : ℕ) := Bool → Signal I → ℝ

variable {I T : ℕ}

/-- Prior probability of θ, with ρ = Pr[G] (p.1159). -/
def prior (ρ : ℝ) (θ : Bool) : ℝ := if θ then ρ else 1 - ρ

/- p.1160: (i) P^G ≠ P^B; (ii) symmetric conditional on θ; (iii) "The probability distribution P
is affiliated": P(θ,x) P(θ',x') ≤ P((θ,x)∨(θ',x')) P((θ,x)∧(θ',x')).
p.1168 (nonconclusive): "conditional on θ ∈ {G,B}, the distribution P has full support". -/
structure Valid (ρ : ℝ) (P : Dist I) : Prop where
  full_support : ∀ θ x, 0 < P θ x
  sum_one : ∀ θ, ∑ x, P θ x = 1
  informative : P true ≠ P false
  symmetric : ∀ θ x (π : Equiv.Perm (Fin I)), P θ (x ∘ π) = P θ x
  affiliated : ∀ θ x θ' x',
    (prior ρ θ * P θ x) * (prior ρ θ' * P θ' x') ≤
      (prior ρ (θ ⊔ θ') * P (θ ⊔ θ') (x ⊔ x')) * (prior ρ (θ ⊓ θ') * P (θ ⊓ θ') (x ⊓ x'))

/- p.1168: "X and Y … have the same univariate marginal distribution μ^θ". -/
def SameMarginals (P Q : Dist I) : Prop :=
  ∀ θ (i : Fin I) (k : Bool),
    ∑ x with x i = k, P θ x = ∑ x with x i = k, Q θ x

/- p.1160-1161, Definition 1 and the strict PQD order: Y ≻_PQD X. `P` is the law of X, `Q` of Y. -/
def StrictPQD (Q P : Signal I → ℝ) : Prop :=
  ∀ z : Signal I,
    (∑ x with x ≤ z, P x ≤ ∑ x with x ≤ z, Q x) ∧
    (∑ x with z ≤ x, P x ≤ ∑ x with z ≤ x, Q x) ∧
    ((∃ i j, i ≠ j ∧ z i = false ∧ z j = false) → ∑ x with x ≤ z, P x < ∑ x with x ≤ z, Q x) ∧
    ((∃ i j, i ≠ j ∧ z i = true ∧ z j = true) → ∑ x with z ≤ x, P x < ∑ x with z ≤ x, Q x)

/- Probabilities on the space of states of the world. p.1160: signals are i.i.d. over time
conditional on θ. -/
def pr (ρ : ℝ) (P : Dist I) (ω : World I T) : ℝ := prior ρ ω.1 * ∏ t, P ω.1 (ω.2 t)

noncomputable def prob (ρ : ℝ) (P : Dist I) (E : Set (World I T)) : ℝ := by
  classical exact ∑ ω, if ω ∈ E then pr ρ P ω else 0

/- p.1162: the type of agent i is the vector of i's T signals. -/
def typ (ω : World I T) (i : Fin I) : Fin T → Bool := fun t => ω.2 t i

/-- Pr[E | X_i = v]. -/
noncomputable def cpr (ρ : ℝ) (P : Dist I) (E : Set (World I T)) (i : Fin I) (v : Fin T → Bool) :
    ℝ := prob ρ P (E ∩ {ω | typ ω i = v}) / prob ρ P {ω | typ ω i = v}

/- p.1162: "B_i^p(E) consists of states ω in which E is p-believed by i, that is, i assigns
probability exceeding p to the event E given her information x_i", B^p = ∩_i B_i^p,
B^{p,ℓ}(E) = B^p(B^{p,ℓ-1}(E)), C^p(E) = ∩_{ℓ≥1} B^{p,ℓ}(E). -/
def Bel (ρ : ℝ) (P : Dist I) (p : ℝ) (E : Set (World I T)) : Set (World I T) :=
  {ω | ∀ i, p < cpr ρ P E i (typ ω i)}

def Common (ρ : ℝ) (P : Dist I) (p : ℝ) (E : Set (World I T)) : Set (World I T) :=
  ⋂ ℓ : ℕ, (Bel ρ P p)^[ℓ + 1] E

def GoodSet : Set (World I T) := {ω | ω.1 = true}
/- p.1163/1168: Ω+ = states in which everyone gets at least one signal X_i = 1. -/
def OmegaPlus : Set (World I T) := {ω | ∀ j, ∃ t, ω.2 t j = true}
/- p.1168: the type who gets no 1-signal, and e_1 = (1,0,…,0). -/
def type0 : Fin T → Bool := fun _ => false
def e1 : Fin T → Bool := fun t => decide (t.val = 0)

noncomputable def rho0 (T : ℕ) (ρ : ℝ) (P : Dist I) (i : Fin I) : ℝ :=
  cpr ρ P (GoodSet : Set (World I T)) i type0
noncomputable def rho1 (T : ℕ) (ρ : ℝ) (P : Dist I) (i : Fin I) : ℝ :=
  cpr ρ P (GoodSet : Set (World I T)) i e1
noncomputable def qval (T : ℕ) (ρ : ℝ) (P : Dist I) (i : Fin I) : ℝ :=
  cpr ρ P (OmegaPlus : Set (World I T)) i e1

/- p.1169, Theorem 2: "Suppose signals X and Y are nonconclusive. (i) For any T, if
ρ0 < qY < qX < ρ1, then for p ∈ (qY, qX), C^p_Y(Ω^G) = ∅ and C^p_X(Ω^G) = Ω+".
`P` is the law of X, `Q` the law of Y. The extra hypothesis `StrictPQD` (p.1160: "Q is more
correlated than P") only weakens the statement, so that refuting it is stronger. -/
def Theorem2i : Prop :=
  ∀ (I T : ℕ), 2 ≤ I → 1 ≤ T → ∀ (ρ : ℝ), 0 < ρ → ρ < 1 → ∀ P Q : Dist I,
    Valid ρ P → Valid ρ Q → SameMarginals P Q → (∀ θ, StrictPQD (Q θ) (P θ)) →
    (∀ i, rho0 T ρ P i < qval T ρ Q i ∧ qval T ρ Q i < qval T ρ P i ∧
      qval T ρ P i < rho1 T ρ P i) →
    ∀ p : ℝ, (∀ i, qval T ρ Q i < p ∧ p < qval T ρ P i) →
      Common ρ Q p (GoodSet : Set (World I T)) = ∅ ∧
      Common ρ P p (GoodSet : Set (World I T)) = OmegaPlus

/-! ## The example: two agents, two periods, Pr[G] = 1/100. -/

/-- A two-agent table in the order (00, 01, 10, 11). -/
def table (a b c d : ℝ) (x : Signal 2) : ℝ :=
  bif x 0 then (bif x 1 then d else c) else (bif x 1 then b else a)

def PX : Dist 2 := fun θ =>
  bif θ then table (1/100) (9/100) (9/100) (81/100)
  else table (998001/1000000) (999/1000000) (999/1000000) (1/1000000)

def QY : Dist 2 := fun θ =>
  bif θ then table (11/1000) (89/1000) (89/1000) (811/1000)
  else table (99800101/100000000) (99899/100000000) (99899/100000000) (101/100000000)

def pstar : ℝ := 1785173932299899/3778020000000000

lemma sum_fin2 {α : Type*} [Fintype α] (f : (Fin 2 → α) → ℝ) :
    ∑ x, f x = ∑ a, ∑ b, f ![a, b] := by
  rw [← (finTwoArrowEquiv α).symm.sum_comp, Fintype.sum_prod_type]
  rfl

lemma vec_eta {α : Type*} (x : Fin 2 → α) : ![x 0, x 1] = x := by
  ext i; revert i; exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩

lemma perm2 (π : Equiv.Perm (Fin 2)) : π = 1 ∨ π = Equiv.swap 0 1 := by
  revert π; decide

lemma table_symm (a b d : ℝ) (x : Signal 2) (π : Equiv.Perm (Fin 2)) :
    table a b b d (x ∘ π) = table a b b d x := by
  rcases perm2 π with rfl | rfl
  · rfl
  · simp only [table, Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right]
    cases x 0 <;> cases x 1 <;> rfl

lemma PX_valid : Valid (1/100) PX where
  full_support θ x := by
    rw [← vec_eta x]
    cases θ <;> cases x 0 <;> cases x 1 <;> norm_num [PX, table]
  sum_one θ := by
    rw [sum_fin2]; cases θ <;> norm_num [PX, table, Fintype.sum_bool]
  informative h := by
    have := congrFun h ![false, false]
    norm_num [PX, table] at this
  symmetric θ x π := by
    cases θ <;> exact table_symm _ _ _ x π
  affiliated θ x θ' x' := by
    have key : ∀ (θ a b θ' c d : Bool),
        (prior (1/100) θ * PX θ ![a, b]) * (prior (1/100) θ' * PX θ' ![c, d]) ≤
        (prior (1/100) (θ || θ') * PX (θ || θ') ![a || c, b || d]) *
          (prior (1/100) (θ && θ') * PX (θ && θ') ![a && c, b && d]) := by
      intro θ a b θ' c d
      cases θ <;> cases a <;> cases b <;> cases θ' <;> cases c <;> cases d <;>
        norm_num [PX, table, prior]
    have s : x ⊔ x' = ![x 0 || x' 0, x 1 || x' 1] := (vec_eta (x ⊔ x')).symm
    have i : x ⊓ x' = ![x 0 && x' 0, x 1 && x' 1] := (vec_eta (x ⊓ x')).symm
    have h := key θ (x 0) (x 1) θ' (x' 0) (x' 1)
    rw [vec_eta x, vec_eta x', ← s, ← i] at h
    exact h

lemma QY_valid : Valid (1/100) QY where
  full_support θ x := by
    rw [← vec_eta x]
    cases θ <;> cases x 0 <;> cases x 1 <;> norm_num [QY, table]
  sum_one θ := by
    rw [sum_fin2]; cases θ <;> norm_num [QY, table, Fintype.sum_bool]
  informative h := by
    have := congrFun h ![false, false]
    norm_num [QY, table] at this
  symmetric θ x π := by
    cases θ <;> exact table_symm _ _ _ x π
  affiliated θ x θ' x' := by
    have key : ∀ (θ a b θ' c d : Bool),
        (prior (1/100) θ * QY θ ![a, b]) * (prior (1/100) θ' * QY θ' ![c, d]) ≤
        (prior (1/100) (θ || θ') * QY (θ || θ') ![a || c, b || d]) *
          (prior (1/100) (θ && θ') * QY (θ && θ') ![a && c, b && d]) := by
      intro θ a b θ' c d
      cases θ <;> cases a <;> cases b <;> cases θ' <;> cases c <;> cases d <;>
        norm_num [QY, table, prior]
    have s : x ⊔ x' = ![x 0 || x' 0, x 1 || x' 1] := (vec_eta (x ⊔ x')).symm
    have i : x ⊓ x' = ![x 0 && x' 0, x 1 && x' 1] := (vec_eta (x ⊓ x')).symm
    have h := key θ (x 0) (x 1) θ' (x' 0) (x' 1)
    rw [vec_eta x, vec_eta x', ← s, ← i] at h
    exact h

lemma same_marginals : SameMarginals PX QY := by
  intro θ i k
  rw [Finset.sum_filter, Finset.sum_filter, sum_fin2, sum_fin2]
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> cases θ <;> cases k <;>
    norm_num [PX, QY, table, Fintype.sum_bool]

lemma strict_PQD : ∀ θ, StrictPQD (QY θ) (PX θ) := by
  intro θ z
  rw [← vec_eta z]
  simp only [Finset.sum_filter, sum_fin2, Pi.le_def, Fin.forall_fin_two, Fin.exists_fin_two,
    Bool.le_iff_imp]
  cases θ <;> cases z 0 <;> cases z 1 <;> norm_num [PX, QY, table, Fintype.sum_bool]

lemma prob_22 (ρ : ℝ) (P : Dist 2) (E : Set (World 2 2)) [DecidablePred (· ∈ E)] :
    prob ρ P E = ∑ θ : Bool, ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
      if (θ, ![![a, b], ![c, d]]) ∈ E then
        prior ρ θ * (P θ ![a, b] * P θ ![c, d]) else 0 := by
  unfold prob
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [sum_fin2, sum_fin2]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_fin2]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [pr, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr

/-- Evaluates a conditional probability in the two-agent, two-period model. -/
macro "eval22" : tactic => `(tactic|
  (classical
   unfold cpr
   simp only [prob_22]
   simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, GoodSet, OmegaPlus, typ, type0, e1, funext_iff,
     Fin.forall_fin_two, Fin.exists_fin_two, Fintype.sum_bool, Matrix.cons_val_zero,
     Matrix.cons_val_one, Fin.val_zero, Fin.val_one]
   norm_num [PX, QY, table, prior, pstar]))

lemma rho0_PX : ∀ i, rho0 2 (1/100) PX i < qval 2 (1/100) QY i := by
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> unfold rho0 qval <;> eval22

lemma rho0_same : ∀ i, rho0 2 (1/100) PX i = rho0 2 (1/100) QY i ∧
    rho1 2 (1/100) PX i = rho1 2 (1/100) QY i := by
  refine Fin.forall_fin_two.2 ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [rho0, rho1] <;> eval22

lemma qY_lt_qX : ∀ i, qval 2 (1/100) QY i < qval 2 (1/100) PX i := by
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> unfold qval <;> eval22

lemma qX_lt_rho1 : ∀ i, qval 2 (1/100) PX i < rho1 2 (1/100) PX i := by
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> unfold qval rho1 <;> eval22

lemma p_between : ∀ i, qval 2 (1/100) QY i < pstar ∧ pstar < qval 2 (1/100) PX i := by
  refine Fin.forall_fin_two.2 ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> unfold qval <;> eval22

/-- "Both agents received two 1-signals". -/
def AllOnes : Set (World 2 2) := {ω | ∀ t i, ω.2 t i = true}

lemma allOnes_typ (ω : World 2 2) (h : ω ∈ AllOnes) (i : Fin 2) : typ ω i = fun _ => true := by
  funext t; exact h t i

/-- Under Y, a type with two 1s gives more than `pstar` to `AllOnes`. -/
lemma believes_allOnes : ∀ i, pstar < cpr (1/100) QY AllOnes i (fun _ => true) := by
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> unfold AllOnes <;> eval22

lemma believes_good : ∀ i, pstar < cpr (1/100) QY (GoodSet : Set (World 2 2)) i
    (fun _ => true) := by
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> eval22

lemma pr_nonneg (ω : World 2 2) : 0 ≤ pr (1/100) QY ω := by
  unfold pr prior
  refine mul_nonneg (by split_ifs <;> norm_num) (Finset.prod_nonneg fun t _ => ?_)
  exact (QY_valid.full_support _ _).le

lemma prob_mono {E F : Set (World 2 2)} (h : E ⊆ F) :
    prob (1/100) QY E ≤ prob (1/100) QY F := by
  classical
  unfold prob
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hE : ω ∈ E
  · simp [hE, h hE]
  · simp only [hE, ite_false]
    split_ifs
    · exact pr_nonneg ω
    · exact le_rfl

lemma prob_nonneg (E : Set (World 2 2)) : 0 ≤ prob (1/100) QY E := by
  classical
  unfold prob
  refine Finset.sum_nonneg fun ω _ => ?_
  split_ifs
  · exact pr_nonneg ω
  · exact le_rfl

lemma Bel_mono {p : ℝ} {E F : Set (World 2 2)} (h : E ⊆ F) :
    Bel (1/100) QY p E ⊆ Bel (1/100) QY p F := by
  intro ω hω i
  refine lt_of_lt_of_le (hω i) ?_
  exact div_le_div_of_nonneg_right (prob_mono (inter_subset_inter_left _ h)) (prob_nonneg _)

lemma allOnes_evident : AllOnes ⊆ Bel (1/100) QY pstar AllOnes := by
  intro ω hω i
  rw [allOnes_typ ω hω i]; exact believes_allOnes i

lemma allOnes_good : AllOnes ⊆ Bel (1/100) QY pstar (GoodSet : Set (World 2 2)) := by
  intro ω hω i
  rw [allOnes_typ ω hω i]; exact believes_good i

lemma allOnes_common : AllOnes ⊆ Common (1/100) QY pstar (GoodSet : Set (World 2 2)) := by
  refine subset_iInter fun ℓ => ?_
  induction ℓ with
  | zero => exact allOnes_good
  | succ ℓ ih =>
    rw [Function.iterate_succ_apply']
    exact allOnes_evident.trans (Bel_mono ih)

/-- With Y, the event G is common p-believed somewhere, although p ∈ (qY, qX). -/
theorem common_Y_nonempty :
    Common (1/100) QY pstar (GoodSet : Set (World 2 2)) ≠ ∅ := by
  have h : ((true, fun _ _ => true) : World 2 2) ∈ AllOnes := fun _ _ => rfl
  exact Set.nonempty_iff_ne_empty.1 ⟨_, allOnes_common h⟩

theorem theorem2i_false : ¬ Theorem2i := fun h =>
  common_Y_nonempty (h 2 2 le_rfl (by norm_num) (1/100) (by norm_num) (by norm_num) PX QY
    PX_valid QY_valid same_marginals strict_PQD
    (fun i => ⟨rho0_PX i, qY_lt_qX i, qX_lt_rho1 i⟩) pstar p_between).1

end F4

end

#print axioms F4.theorem2i_false
#print axioms F4.common_Y_nonempty
