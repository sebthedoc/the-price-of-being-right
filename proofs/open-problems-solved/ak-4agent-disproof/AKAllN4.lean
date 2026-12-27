import Mathlib

/-!
# Counterexample to Uniqueness of Nash Risk-Sharing Equilibrium for ALL `n ≥ 4, |Ω| ≥ 3`

Paper: Michail Anthropelos and Constantinos Kardaras, "Equilibrium in Risk-Sharing Games",
arXiv:1412.4208v3 (8 Jul 2016), Finance and Stochastics 21(3):815-865 (2017), Sec. 3.4, p. 27.

Building on the exact rational `n = 4, |Ω| = 3` counterexample (`AKUniq.lean`), this file
formalizes the complete lifting theorem to **all `n ≥ 4` agents and all `m = |Ω| ≥ 3` states**:

1. **Base witness (`n = 4, m = 3`)**: exact rational `ℤ₂`-symmetric equilibrium `(δ₀, q₀, C₀)`
   with `δ₀ = (1/100, 1/100, 97/100, 1/100)` and `det(Jr₀) < 0`, cast cleanly to `ℝ`.
2. **State splitting (`m → m + k`)**: splitting state `0` into `k + 1` identical copies with
   probabilities `q 0 / (k + 1)` preserves all equilibrium conditions and the Jacobian matrix
   **identically**, hence `det(Jr') = det(Jr) < 0`.
3. **Agent extension (`n → n + d`)**: adding `d` dummy agents with zero allocation `C = 0` and
   tiny risk tolerance `ε > 0` preserves all equilibrium conditions identically; as `ε → 0`,
   the restricted Jacobian converges entrywise to a block-upper-triangular matrix
   `[Jr, *; 0, I_d]` whose determinant is `det(Jr) < 0`. By continuity of `Matrix.det`,
   some `ε > 0` satisfies `det(Jr'(ε)) < 0`.
4. **Normalization**: dividing `(δ, C)` by `∑ i, δ i > 0` restores `∑ i, δ i = 1` while
   preserving `b`, `J`, and `det(Jr) < 0` identically.
5. **Headline theorem (`ak_all_n4_m3_counterexample`)**: for every `n ≥ 4` and `m ≥ 3`, there
   exists a strictly feasible Nash risk-sharing equilibrium `(δ, q, C)` on `Fin n` agents and
   `Fin m` states with `∑ δ = 1`, `∑ q = 1`, `∑_i J_{ij} = 0`, and strictly negative restricted
   Jacobian determinant `det(Jr) < 0` in the standard basis `e_0 - e_{n-1}, ..., e_{n-2} - e_{n-1}`.

No `sorry`, no custom axioms.
-/

namespace AKAllN4

open scoped BigOperators
open Filter Topology

/-! ## Section 1: Exact rational base witness (`n = 4, m = 3`) -/

def deltaQ : Fin 4 → ℚ
  | 0 => 1 / 100
  | 1 => 1 / 100
  | 2 => 97 / 100
  | 3 => 1 / 100

def deltaNegQ (i : Fin 4) : ℚ := (∑ j : Fin 4, deltaQ j) - deltaQ i

def qQ : Fin 3 → ℚ
  | 0 => 8499 / 25000
  | 1 => 16501 / 50000
  | 2 => 16501 / 50000

def CQ : Fin 4 → Fin 3 → ℚ
  | 0, 0 => 379533 / 283300
  | 0, 1 => -1138599 / 1650100
  | 0, 2 => -1138599 / 1650100
  | 1, 0 => -197967 / 283300
  | 1, 1 => -1623699 / 1650100
  | 1, 2 => 2811501 / 1650100
  | 2, 0 => 16401 / 283300
  | 2, 1 => -49203 / 1650100
  | 2, 2 => -49203 / 1650100
  | 3, 0 => -197967 / 283300
  | 3, 1 => 2811501 / 1650100
  | 3, 2 => -1623699 / 1650100

def bQ (i : Fin 4) (w : Fin 3) : ℚ :=
  (CQ i w + deltaNegQ i) / (CQ i w + ∑ j : Fin 4, deltaQ j)

def SQ (w : Fin 3) : ℚ := ∑ i : Fin 4, deltaQ i * bQ i w

def JQ (i j : Fin 4) : ℚ :=
  (if i = j then ∑ w : Fin 3, qQ w * bQ i w else 0) +
  ∑ w : Fin 3, qQ w * (CQ i w - deltaQ i * bQ i w) * bQ j w / SQ w

def JrQ : Matrix (Fin 3) (Fin 3) ℚ :=
  fun i j => JQ i.castSucc j.castSucc - JQ i.castSucc 3

private lemma deltaQ_pos : ∀ i : Fin 4, 0 < deltaQ i := by
  intro i; fin_cases i <;> norm_num [deltaQ]

private lemma deltaQ_sum : ∑ i : Fin 4, deltaQ i = 1 := by
  norm_num [Fin.sum_univ_four, deltaQ]

private lemma qQ_pos : ∀ w : Fin 3, 0 < qQ w := by
  intro w; fin_cases w <;> norm_num [qQ]

private lemma qQ_sum : ∑ w : Fin 3, qQ w = 1 := by
  norm_num [Fin.sum_univ_three, qQ]

private lemma feasibleQ_pos : ∀ (i : Fin 4) (w : Fin 3), 0 < CQ i w + deltaNegQ i := by
  intro i w; fin_cases i <;> fin_cases w <;>
    norm_num [CQ, deltaNegQ, deltaQ, Fin.sum_univ_four]

private lemma market_clearingQ : ∀ w : Fin 3, ∑ i : Fin 4, CQ i w = 0 := by
  intro w; fin_cases w <;> norm_num [Fin.sum_univ_four, CQ]

private lemma zero_meanQ : ∀ i : Fin 4, ∑ w : Fin 3, qQ w * CQ i w = 0 := by
  intro i; fin_cases i <;> norm_num [Fin.sum_univ_three, qQ, CQ]

private lemma SQ_pos : ∀ w : Fin 3, 0 < SQ w := by
  intro w; fin_cases w <;>
    norm_num [SQ, bQ, deltaNegQ, deltaQ_sum, deltaQ, CQ, Fin.sum_univ_four]

private lemma jacobian_col_sumQ : ∀ j : Fin 4, ∑ i : Fin 4, JQ i j = 0 := by
  intro j; fin_cases j <;>
    norm_num [JQ, SQ, bQ, deltaNegQ, deltaQ_sum, deltaQ, qQ, CQ,
      Fin.sum_univ_four, Fin.sum_univ_three]

private lemma det_JrQ_neg : JrQ.det < 0 := by
  rw [Matrix.det_fin_three]
  norm_num [JrQ, JQ, SQ, bQ, deltaNegQ, deltaQ_sum, deltaQ, qQ, CQ,
    Fin.sum_univ_four, Fin.sum_univ_three]

/-! ## Section 2: General real-valued equilibrium definitions -/

section General

variable {I Ω : Type*} [Fintype I] [Fintype Ω] [DecidableEq I]

/-- Complementary risk tolerance `δ_{-i} = (∑ j, δ j) - δ i`. -/
def deltaNeg (δ : I → ℝ) (i : I) : ℝ := (∑ j : I, δ j) - δ i

/-- Weight `b i w = (C i w + δ_{-i}) / (C i w + ∑ j, δ j)`. -/
noncomputable def bFun (δ : I → ℝ) (C : I → Ω → ℝ) (i : I) (w : Ω) : ℝ :=
  (C i w + deltaNeg δ i) / (C i w + ∑ j : I, δ j)

/-- Denominator `S w = ∑ i, δ i * b i w`. -/
noncomputable def SFun (δ : I → ℝ) (C : I → Ω → ℝ) (w : Ω) : ℝ :=
  ∑ i : I, δ i * bFun δ C i w

/-- Exact equilibrium Jacobian `J = dF/dz` of `F_i(z) = E_{Q(z)}[C_i(z)]`. -/
noncomputable def JFun (δ : I → ℝ) (q : Ω → ℝ) (C : I → Ω → ℝ) (i j : I) : ℝ :=
  (if i = j then ∑ w : Ω, q w * bFun δ C i w else 0) +
  ∑ w : Ω, q w * (C i w - δ i * bFun δ C i w) * bFun δ C j w / SFun δ C w

/-- Restricted Jacobian matrix relative to reference agent `ref : I`,
    in the basis `{e_i - e_ref : i ≠ ref}`. -/
noncomputable def JrFun (δ : I → ℝ) (q : Ω → ℝ) (C : I → Ω → ℝ) (ref : I) :
    Matrix {i : I // i ≠ ref} {j : I // j ≠ ref} ℝ :=
  fun i j => JFun δ q C i.1 j.1 - JFun δ q C i.1 ref

/-- Standard restricted Jacobian on `Fin (n + 1)` using reference agent `Fin.last n`. -/
noncomputable def JrStd {n : ℕ} (δ : Fin (n + 1) → ℝ) (q : Ω → ℝ) (C : Fin (n + 1) → Ω → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => JFun δ q C i.castSucc j.castSucc - JFun δ q C i.castSucc (Fin.last n)

/-- A strictly feasible Nash equilibrium with strictly negative restricted Jacobian determinant
    (before requiring `∑ δ = 1`). -/
structure NegJacWitness (I Ω : Type*) [Fintype I] [Fintype Ω] [DecidableEq I] where
  δ : I → ℝ
  q : Ω → ℝ
  C : I → Ω → ℝ
  ref : I
  δ_pos : ∀ i, 0 < δ i
  q_pos : ∀ w, 0 < q w
  q_sum : ∑ w, q w = 1
  feas : ∀ i w, 0 < C i w + deltaNeg δ i
  market_clearing : ∀ w, ∑ i, C i w = 0
  zero_mean : ∀ i, ∑ w, q w * C i w = 0
  S_pos : ∀ w, 0 < SFun δ C w
  col_sum : ∀ j, ∑ i, JFun δ q C i j = 0
  det_neg : (JrFun δ q C ref).det < 0

/-- Column sum of `J` vanishes automatically from market clearing and `S w ≠ 0`. -/
lemma JFun_col_sum_eq_zero (δ : I → ℝ) (q : Ω → ℝ) (C : I → Ω → ℝ)
    (h_mc : ∀ w, ∑ i, C i w = 0) (hS : ∀ w, SFun δ C w ≠ 0) (j : I) :
    ∑ i : I, JFun δ q C i j = 0 := by
  simp only [JFun, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]
  have hinner : ∀ w : Ω,
      ∑ i : I, q w * (C i w - δ i * bFun δ C i w) * bFun δ C j w / SFun δ C w =
      -(q w * bFun δ C j w) := by
    intro w
    have hfactor :
        ∑ i : I, q w * (C i w - δ i * bFun δ C i w) * bFun δ C j w / SFun δ C w =
        (∑ i : I, (C i w - δ i * bFun δ C i w)) * (q w * bFun δ C j w / SFun δ C w) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro i _; ring
    rw [hfactor, Finset.sum_sub_distrib, h_mc w, zero_sub]
    change -(SFun δ C w) * (q w * bFun δ C j w / SFun δ C w) = -(q w * bFun δ C j w)
    have hSw := hS w
    field_simp [hSw]
  simp_rw [hinner, Finset.sum_neg_distrib, add_neg_cancel]

omit [Fintype Ω] [DecidableEq I] in
/-- Denominator `C i w + ∑ j, δ j > 0` whenever `δ i > 0` and `C i w + δ_{-i} > 0`. -/
lemma denom_pos {δ : I → ℝ} {C : I → Ω → ℝ}
    (hδ : ∀ i, 0 < δ i) (hfeas : ∀ i w, 0 < C i w + deltaNeg δ i) (i : I) (w : Ω) :
    0 < C i w + ∑ j : I, δ j := by
  have h1 := hfeas i w
  have h2 := hδ i
  simp only [deltaNeg] at h1
  linarith

omit [Fintype Ω] [DecidableEq I] in
/-- Positivity of `bFun` and `SFun` from `δ > 0` and strict feasibility. -/
lemma bFun_pos {δ : I → ℝ} {C : I → Ω → ℝ}
    (hδ : ∀ i, 0 < δ i) (hfeas : ∀ i w, 0 < C i w + deltaNeg δ i) (i : I) (w : Ω) :
    0 < bFun δ C i w :=
  div_pos (hfeas i w) (denom_pos hδ hfeas i w)

omit [Fintype Ω] [DecidableEq I] in
lemma SFun_pos {δ : I → ℝ} {C : I → Ω → ℝ} [Nonempty I]
    (hδ : ∀ i, 0 < δ i) (hfeas : ∀ i w, 0 < C i w + deltaNeg δ i) (w : Ω) :
    0 < SFun δ C w := by
  apply Finset.sum_pos
  · intro i _; exact mul_pos (hδ i) (bFun_pos hδ hfeas i w)
  · exact Finset.univ_nonempty

/-! ## Section 3: Base witness lifted to `ℝ` -/

lemma deltaR_cast : (fun i : Fin 4 => (deltaQ i : ℝ)) = fun i => (deltaQ i : ℝ) := rfl

private lemma bFun_cast_eq (i : Fin 4) (w : Fin 3) :
    bFun (fun i => (deltaQ i : ℝ)) (fun i w => (CQ i w : ℝ)) i w = (bQ i w : ℝ) := by
  simp only [bFun, bQ, deltaNeg, deltaNegQ]
  push_cast
  rfl

private lemma SFun_cast_eq (w : Fin 3) :
    SFun (fun i => (deltaQ i : ℝ)) (fun i w => (CQ i w : ℝ)) w = (SQ w : ℝ) := by
  simp only [SFun, SQ]
  push_cast
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [bFun_cast_eq]

private lemma JFun_cast_eq (i j : Fin 4) :
    JFun (fun i => (deltaQ i : ℝ)) (fun w => (qQ w : ℝ)) (fun i w => (CQ i w : ℝ)) i j =
    (JQ i j : ℝ) := by
  simp only [JFun, JQ, Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_sub]
  congr 1
  · split_ifs
    · push_cast
      refine Finset.sum_congr rfl ?_; intro w _; rw [bFun_cast_eq]
    · norm_num
  · refine Finset.sum_congr rfl ?_
    intro w _
    rw [bFun_cast_eq, bFun_cast_eq, SFun_cast_eq]

private def fin3EquivSub : Fin 3 ≃ {i : Fin 4 // i ≠ 3} where
  toFun i := ⟨i.castSucc, Fin.castSucc_ne_last i⟩
  invFun i := i.1.castPred i.2
  left_inv _ := Fin.castPred_castSucc
  right_inv i := Subtype.ext (Fin.castSucc_castPred i.1 i.2)

noncomputable def baseWitness : NegJacWitness (Fin 4) (Fin 3) where
  δ i := (deltaQ i : ℝ)
  q w := (qQ w : ℝ)
  C i w := (CQ i w : ℝ)
  ref := 3
  δ_pos i := by exact_mod_cast deltaQ_pos i
  q_pos w := by exact_mod_cast qQ_pos w
  q_sum := by exact_mod_cast qQ_sum
  feas i w := by
    simp only [deltaNeg]
    have h := feasibleQ_pos i w
    simp only [deltaNegQ] at h
    exact_mod_cast h
  market_clearing w := by exact_mod_cast market_clearingQ w
  zero_mean i := by exact_mod_cast zero_meanQ i
  S_pos w := by rw [SFun_cast_eq]; exact_mod_cast SQ_pos w
  col_sum j := by
    have h := jacobian_col_sumQ j
    simp_rw [JFun_cast_eq]
    exact_mod_cast h
  det_neg := by
    have hmat :
        (JrFun (fun i => (deltaQ i : ℝ)) (fun w => (qQ w : ℝ)) (fun i w => (CQ i w : ℝ)) 3).reindex
          fin3EquivSub.symm fin3EquivSub.symm =
        JrQ.map (Rat.castHom ℝ) := by
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, JrFun, Matrix.map_apply,
        Rat.coe_castHom, JrQ, fin3EquivSub, Equiv.symm_symm, Equiv.coe_fn_mk]
      rw [JFun_cast_eq, JFun_cast_eq]
      push_cast; rfl
    have hdet :
        (JrFun (fun i => (deltaQ i : ℝ)) (fun w => (qQ w : ℝ)) (fun i w => (CQ i w : ℝ)) 3).det =
        ((JrQ.det : ℚ) : ℝ) := by
      have h1 := Matrix.det_reindex_self fin3EquivSub.symm
        (JrFun (fun i => (deltaQ i : ℝ)) (fun w => (qQ w : ℝ)) (fun i w => (CQ i w : ℝ)) 3)
      rw [← h1, hmat]
      exact (RingHom.map_det (Rat.castHom ℝ) JrQ).symm
    rw [hdet]
    exact_mod_cast det_JrQ_neg

/-! ## Section 4: Exact state-splitting lift (`Ω → Ω ⊕ Fin k`) -/

/-- Split a chosen state `w₀ : Ω` into `k + 1` identical copies with probabilities
    `q w₀ / (k + 1)`. Every equilibrium quantity and the Jacobian matrix are preserved
    identically! -/
noncomputable def stateSplitLift [DecidableEq Ω] (W : NegJacWitness I Ω) (w₀ : Ω) (k : ℕ) :
    NegJacWitness I (Ω ⊕ Fin k) := by
  let q' : Ω ⊕ Fin k → ℝ := fun s =>
    match s with
    | Sum.inl w => if w = w₀ then W.q w₀ / (k + 1 : ℝ) else W.q w
    | Sum.inr _ => W.q w₀ / (k + 1 : ℝ)
  let C' : I → Ω ⊕ Fin k → ℝ := fun i s =>
    match s with
    | Sum.inl w => W.C i w
    | Sum.inr _ => W.C i w₀
  have hsum_split : ∀ f : Ω → ℝ,
      ∑ s : Ω ⊕ Fin k, q' s * (match s with | Sum.inl w => f w | Sum.inr _ => f w₀) =
      ∑ w : Ω, W.q w * f w := by
    intro f
    rw [Fintype.sum_sum_type]
    have hpos_k : (k + 1 : ℝ) ≠ 0 := by positivity
    have h_inr : ∑ _r : Fin k, W.q w₀ / (k + 1 : ℝ) * f w₀ =
        (k : ℝ) * (W.q w₀ / (k + 1 : ℝ) * f w₀) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [show (∑ r : Fin k, q' (Sum.inr r) * f w₀) =
        ∑ _r : Fin k, W.q w₀ / (k + 1 : ℝ) * f w₀ from rfl, h_inr]
    have h_inl :
        ∑ w : Ω, q' (Sum.inl w) * f w =
        (∑ w ∈ Finset.univ.erase w₀, W.q w * f w) + W.q w₀ / (k + 1 : ℝ) * f w₀ := by
      rw [← Finset.add_sum_erase Finset.univ (fun w => q' (Sum.inl w) * f w) (Finset.mem_univ w₀)]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl ?_
        intro w hw
        have hne : w ≠ w₀ := (Finset.mem_erase.mp hw).1
        simp [q', hne]
      · simp [q']
    rw [h_inl, add_assoc]
    have hcomb :
        W.q w₀ / (k + 1 : ℝ) * f w₀ + (k : ℝ) * (W.q w₀ / (k + 1 : ℝ) * f w₀) =
        W.q w₀ * f w₀ := by
      field_simp [hpos_k]
      ring
    rw [hcomb, add_comm]
    exact Finset.add_sum_erase Finset.univ (fun w => W.q w * f w) (Finset.mem_univ w₀)
  have hJ_eq : ∀ i j : I, JFun W.δ q' C' i j = JFun W.δ W.q W.C i j := by
    intro i j
    simp only [JFun]
    congr 1
    · split_ifs
      · simpa [bFun, C'] using hsum_split (fun w => bFun W.δ W.C i w)
      · rfl
    · have h := hsum_split
        (fun w => (W.C i w - W.δ i * bFun W.δ W.C i w) * bFun W.δ W.C j w / SFun W.δ W.C w)
      have hlhs :
          ∑ s : Ω ⊕ Fin k,
            q' s * (C' i s - W.δ i * bFun W.δ C' i s) * bFun W.δ C' j s / SFun W.δ C' s =
          ∑ s : Ω ⊕ Fin k,
            q' s * (match s with
              | Sum.inl w => (W.C i w - W.δ i * bFun W.δ W.C i w) * bFun W.δ W.C j w / SFun W.δ W.C w
              | Sum.inr _ => (W.C i w₀ - W.δ i * bFun W.δ W.C i w₀) * bFun W.δ W.C j w₀ / SFun W.δ W.C w₀) := by
        refine Finset.sum_congr rfl ?_
        intro s _
        cases s <;> simp [C', bFun, SFun] <;> ring
      rw [hlhs, h]
      refine Finset.sum_congr rfl ?_
      intro w _; ring
  exact
    { δ := W.δ
      q := q'
      C := C'
      ref := W.ref
      δ_pos := W.δ_pos
      q_pos := by
        intro s
        cases s with
        | inl w =>
          simp only [q']
          split_ifs
          · exact div_pos (W.q_pos w₀) (by positivity)
          · exact W.q_pos w
        | inr _ =>
          exact div_pos (W.q_pos w₀) (by positivity)
      q_sum := by
        have h := hsum_split (fun _ => (1 : ℝ))
        simpa [W.q_sum] using h
      feas := by
        intro i s
        cases s with
        | inl w => exact W.feas i w
        | inr _ => exact W.feas i w₀
      market_clearing := by
        intro s
        cases s with
        | inl w => exact W.market_clearing w
        | inr _ => exact W.market_clearing w₀
      zero_mean := by
        intro i
        have h := hsum_split (fun w => W.C i w)
        simpa [C', W.zero_mean i] using h
      S_pos := by
        intro s
        cases s with
        | inl w => exact W.S_pos w
        | inr _ => exact W.S_pos w₀
      col_sum := by
        intro j
        simp_rw [hJ_eq]
        exact W.col_sum j
      det_neg := by
        have hJr : JrFun W.δ q' C' W.ref = JrFun W.δ W.q W.C W.ref := by
          ext i j
          simp only [JrFun]
          rw [hJ_eq, hJ_eq]
        rw [hJr]
        exact W.det_neg }

/-! ## Section 5: Agent-extension lift (`I → I ⊕ Fin d`) via continuity of `det` -/

private lemma tendsto_sum_finset {α : Type*} (s : Finset α) (f : α → ℝ → ℝ) (L : α → ℝ)
    (h : ∀ a ∈ s, Tendsto (f a) (𝓝 0) (𝓝 (L a))) :
    Tendsto (fun ε => ∑ a ∈ s, f a ε) (𝓝 0) (𝓝 (∑ a ∈ s, L a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

/-- Add `d` dummy agents with risk tolerance `ε > 0` and zero allocation `C = 0`.
    All equilibrium conditions hold for EVERY `ε > 0`; as `ε → 0`, the restricted Jacobian
    converges entrywise to a block-upper-triangular matrix `[Jr, *; 0, I_d]` with the same
    strictly negative determinant. -/
noncomputable def agentExtendLift (W : NegJacWitness I Ω) (d : ℕ) :
    NegJacWitness (I ⊕ Fin d) Ω := by
  let δExt : ℝ → I ⊕ Fin d → ℝ := fun ε x =>
    match x with
    | Sum.inl i => W.δ i
    | Sum.inr _ => ε
  let CExt : I ⊕ Fin d → Ω → ℝ := fun x w =>
    match x with
    | Sum.inl i => W.C i w
    | Sum.inr _ => 0
  let ref' : I ⊕ Fin d := Sum.inl W.ref
  -- Equivalence `{x : I ⊕ Fin d // x ≠ Sum.inl W.ref} ≃ {i : I // i ≠ W.ref} ⊕ Fin d`
  let eSub : {x : I ⊕ Fin d // x ≠ ref'} ≃ ({i : I // i ≠ W.ref} ⊕ Fin d) :=
    { toFun := fun ⟨x, hx⟩ =>
        match x with
        | Sum.inl i => Sum.inl ⟨i, fun h => hx (by simp [ref', h])⟩
        | Sum.inr r => Sum.inr r
      invFun := fun y =>
        match y with
        | Sum.inl ⟨i, hi⟩ => ⟨Sum.inl i, fun h => hi (by simpa [ref'] using h)⟩
        | Sum.inr r => ⟨Sum.inr r, by simp [ref']⟩
      left_inv := fun ⟨x, _⟩ => by cases x <;> rfl
      right_inv := fun y => by cases y <;> rfl }
  have hδ_sum : ∀ ε : ℝ, ∑ x : I ⊕ Fin d, δExt ε x = (∑ i : I, W.δ i) + (d : ℝ) * ε := by
    intro ε
    rw [Fintype.sum_sum_type]
    simp [δExt, Finset.sum_const, nsmul_eq_mul]
  have hδ_pos_tot : 0 < ∑ i : I, W.δ i :=
    Finset.sum_pos (fun i _ => W.δ_pos i) ⟨W.ref, Finset.mem_univ _⟩
  have hδ_ne_tot : (∑ i : I, W.δ i) ≠ 0 := ne_of_gt hδ_pos_tot
  -- Continuity/limit of bFun, SFun, JFun as ε → 0
  have ht_sum : Tendsto (fun ε : ℝ => ∑ x : I ⊕ Fin d, δExt ε x) (𝓝 0) (𝓝 (∑ i : I, W.δ i)) := by
    simp_rw [hδ_sum]
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id) :
      Tendsto (fun ε : ℝ => (∑ i : I, W.δ i) + (d : ℝ) * ε) (𝓝 0) (𝓝 ((∑ i : I, W.δ i) + (d : ℝ) * 0)))
  have ht_deltaNeg_inl : ∀ i : I,
      Tendsto (fun ε : ℝ => deltaNeg (δExt ε) (Sum.inl i)) (𝓝 0) (𝓝 (deltaNeg W.δ i)) := by
    intro i
    simp only [deltaNeg, δExt]
    exact ht_sum.sub tendsto_const_nhds
  have ht_deltaNeg_inr : ∀ r : Fin d,
      Tendsto (fun ε : ℝ => deltaNeg (δExt ε) (Sum.inr r)) (𝓝 0) (𝓝 (∑ i : I, W.δ i)) := by
    intro r
    have hfun : (fun ε : ℝ => deltaNeg (δExt ε) (Sum.inr r)) =
        (fun ε : ℝ => (∑ x : I ⊕ Fin d, δExt ε x) - ε) := rfl
    rw [hfun]
    simpa using ht_sum.sub tendsto_id
  have ht_b_inl : ∀ (i : I) (w : Ω),
      Tendsto (fun ε : ℝ => bFun (δExt ε) CExt (Sum.inl i) w) (𝓝 0) (𝓝 (bFun W.δ W.C i w)) := by
    intro i w
    simp only [bFun, CExt]
    exact (tendsto_const_nhds.add (ht_deltaNeg_inl i)).div
      (tendsto_const_nhds.add ht_sum)
      (ne_of_gt (denom_pos W.δ_pos W.feas i w))
  have ht_b_inr : ∀ (r : Fin d) (w : Ω),
      Tendsto (fun ε : ℝ => bFun (δExt ε) CExt (Sum.inr r) w) (𝓝 0) (𝓝 1) := by
    intro r w
    have hfun : (fun ε : ℝ => bFun (δExt ε) CExt (Sum.inr r) w) =
        (fun ε : ℝ => deltaNeg (δExt ε) (Sum.inr r) / (∑ x : I ⊕ Fin d, δExt ε x)) := by
      funext ε; simp [bFun, CExt]
    rw [hfun]
    have hdiv : Tendsto (fun ε : ℝ => deltaNeg (δExt ε) (Sum.inr r) / (∑ x : I ⊕ Fin d, δExt ε x))
        (𝓝 0) (𝓝 ((∑ i : I, W.δ i) / (∑ i : I, W.δ i))) :=
      (ht_deltaNeg_inr r).div ht_sum hδ_ne_tot
    rwa [div_self hδ_ne_tot] at hdiv
  have ht_S : ∀ w : Ω,
      Tendsto (fun ε : ℝ => SFun (δExt ε) CExt w) (𝓝 0) (𝓝 (SFun W.δ W.C w)) := by
    intro w
    have hEq : ∀ ε : ℝ,
        SFun (δExt ε) CExt w =
        (∑ i : I, W.δ i * bFun (δExt ε) CExt (Sum.inl i) w) +
        (∑ r : Fin d, ε * bFun (δExt ε) CExt (Sum.inr r) w) := by
      intro ε
      simp only [SFun, Fintype.sum_sum_type, δExt]
    simp_rw [hEq]
    have h1 : Tendsto (fun ε : ℝ => ∑ i : I, W.δ i * bFun (δExt ε) CExt (Sum.inl i) w)
        (𝓝 0) (𝓝 (SFun W.δ W.C w)) := by
      unfold SFun
      exact tendsto_sum_finset Finset.univ
        (fun i ε => W.δ i * bFun (δExt ε) CExt (Sum.inl i) w)
        (fun i => W.δ i * bFun W.δ W.C i w)
        (fun i _ => Tendsto.const_mul (W.δ i) (ht_b_inl i w))
    have h2 : Tendsto (fun ε : ℝ => ∑ r : Fin d, ε * bFun (δExt ε) CExt (Sum.inr r) w)
        (𝓝 0) (𝓝 0) := by
      have h2' := tendsto_sum_finset Finset.univ
        (fun (r : Fin d) ε => ε * bFun (δExt ε) CExt (Sum.inr r) w)
        (fun _ => 0)
        (fun r _ => by
          have hm : Tendsto (fun ε : ℝ => ε * bFun (δExt ε) CExt (Sum.inr r) w) (𝓝 0) (𝓝 (0 * 1)) :=
            tendsto_id.mul (ht_b_inr r w)
          rwa [zero_mul] at hm)
      rwa [Finset.sum_const_zero] at h2'
    have h12 := h1.add h2
    rwa [add_zero] at h12
  have ht_b_lim : ∀ (y : I ⊕ Fin d) (w : Ω),
      ∃ L : ℝ, Tendsto (fun ε : ℝ => bFun (δExt ε) CExt y w) (𝓝 0) (𝓝 L) := by
    intro y w
    cases y with
    | inl i => exact ⟨bFun W.δ W.C i w, ht_b_inl i w⟩
    | inr r => exact ⟨1, ht_b_inr r w⟩
  have ht_J_inl_inl : ∀ i j : I,
      Tendsto (fun ε : ℝ => JFun (δExt ε) W.q CExt (Sum.inl i) (Sum.inl j))
        (𝓝 0) (𝓝 (JFun W.δ W.q W.C i j)) := by
    intro i j
    simp only [JFun, Sum.inl.injEq, δExt, CExt]
    refine Tendsto.add ?_ ?_
    · split_ifs
      · exact tendsto_sum_finset Finset.univ
          (fun w ε => W.q w * bFun (δExt ε) CExt (Sum.inl i) w)
          (fun w => W.q w * bFun W.δ W.C i w)
          (fun w _ => Tendsto.const_mul (W.q w) (ht_b_inl i w))
      · exact tendsto_const_nhds
    · exact tendsto_sum_finset Finset.univ
        (fun w ε => W.q w * (W.C i w - W.δ i * bFun (δExt ε) CExt (Sum.inl i) w) *
          bFun (δExt ε) CExt (Sum.inl j) w / SFun (δExt ε) CExt w)
        (fun w => W.q w * (W.C i w - W.δ i * bFun W.δ W.C i w) *
          bFun W.δ W.C j w / SFun W.δ W.C w)
        (fun w _ =>
          (((tendsto_const_nhds.sub (Tendsto.const_mul (W.δ i) (ht_b_inl i w))).const_mul (W.q w)).mul
            (ht_b_inl j w)).div (ht_S w) (ne_of_gt (W.S_pos w)))
  have ht_J_inr_any : ∀ (r : Fin d) (y : I ⊕ Fin d),
      Tendsto (fun ε : ℝ => JFun (δExt ε) W.q CExt (Sum.inr r) y)
        (𝓝 0) (𝓝 (if Sum.inr r = y then (1 : ℝ) else 0)) := by
    intro r y
    simp only [JFun, δExt, CExt]
    have h1 :
        Tendsto (fun ε : ℝ => if Sum.inr r = y then ∑ w : Ω, W.q w * bFun (δExt ε) CExt (Sum.inr r) w else 0)
          (𝓝 0) (𝓝 (if Sum.inr r = y then (1 : ℝ) else 0)) := by
      split_ifs
      · have hsum : Tendsto (fun ε : ℝ => ∑ w : Ω, W.q w * bFun (δExt ε) CExt (Sum.inr r) w)
            (𝓝 0) (𝓝 (∑ w : Ω, W.q w * 1)) :=
          tendsto_sum_finset Finset.univ
            (fun w ε => W.q w * bFun (δExt ε) CExt (Sum.inr r) w)
            (fun w => W.q w * 1)
            (fun w _ => Tendsto.const_mul (W.q w) (ht_b_inr r w))
        simpa [W.q_sum] using hsum
      · exact tendsto_const_nhds
    have h2 :
        Tendsto (fun ε : ℝ =>
          ∑ w : Ω, W.q w * (0 - ε * bFun (δExt ε) CExt (Sum.inr r) w) *
            bFun (δExt ε) CExt y w / SFun (δExt ε) CExt w)
          (𝓝 0) (𝓝 0) := by
      have hterm : ∀ w : Ω,
          Tendsto (fun ε : ℝ =>
            W.q w * (0 - ε * bFun (δExt ε) CExt (Sum.inr r) w) *
              bFun (δExt ε) CExt y w / SFun (δExt ε) CExt w)
            (𝓝 0) (𝓝 0) := by
        intro w
        obtain ⟨L, hL⟩ := ht_b_lim y w
        have hnum := (((tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝 0) (𝓝 0)).sub
          (tendsto_id.mul (ht_b_inr r w))).const_mul (W.q w)).mul hL
        have hdiv := hnum.div (ht_S w) (ne_of_gt (W.S_pos w))
        have hzero : W.q w * (0 - 0 * 1) * L / SFun W.δ W.C w = 0 := by ring
        rw [hzero] at hdiv
        exact hdiv
      simpa using tendsto_sum_finset Finset.univ
        (fun w ε => W.q w * (0 - ε * bFun (δExt ε) CExt (Sum.inr r) w) *
          bFun (δExt ε) CExt y w / SFun (δExt ε) CExt w)
        (fun _ => 0) (fun w _ => hterm w)
    simpa using h1.add h2
  -- Build the limit block matrix `M₀ = fromBlocks (JrFun W.δ W.q W.C W.ref) B 0 1`
  let B : Matrix {i : I // i ≠ W.ref} (Fin d) ℝ :=
    fun i _ =>
      (∑ w : Ω, W.q w * (W.C i.1 w - W.δ i.1 * bFun W.δ W.C i.1 w) * 1 / SFun W.δ W.C w) -
      JFun W.δ W.q W.C i.1 W.ref
  let M : ℝ → Matrix ({i : I // i ≠ W.ref} ⊕ Fin d) ({j : I // j ≠ W.ref} ⊕ Fin d) ℝ :=
    fun ε => (JrFun (δExt ε) W.q CExt ref').reindex eSub eSub
  let M₀ : Matrix ({i : I // i ≠ W.ref} ⊕ Fin d) ({j : I // j ≠ W.ref} ⊕ Fin d) ℝ :=
    Matrix.fromBlocks (JrFun W.δ W.q W.C W.ref) B 0 1
  have ht_M : ∀ a b, Tendsto (fun ε : ℝ => M ε a b) (𝓝 0) (𝓝 (M₀ a b)) := by
    intro a b
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        simp only [M, M₀, Matrix.reindex_apply, Matrix.submatrix_apply, JrFun,
          Matrix.fromBlocks_apply₁₁, eSub, Equiv.coe_fn_symm_mk, ref']
        exact (ht_J_inl_inl i.1 j.1).sub (ht_J_inl_inl i.1 W.ref)
      | inr r =>
        simp only [M, M₀, Matrix.reindex_apply, Matrix.submatrix_apply, JrFun,
          Matrix.fromBlocks_apply₁₂, eSub, Equiv.coe_fn_symm_mk, ref']
        have h1 : Tendsto (fun ε : ℝ => JFun (δExt ε) W.q CExt (Sum.inl i.1) (Sum.inr r))
            (𝓝 0) (𝓝 (∑ w : Ω, W.q w * (W.C i.1 w - W.δ i.1 * bFun W.δ W.C i.1 w) * 1 / SFun W.δ W.C w)) := by
          simp only [JFun, reduceCtorEq, ↓reduceIte, zero_add, δExt, CExt]
          exact tendsto_sum_finset Finset.univ
            (fun w ε => W.q w * (W.C i.1 w - W.δ i.1 * bFun (δExt ε) CExt (Sum.inl i.1) w) *
              bFun (δExt ε) CExt (Sum.inr r) w / SFun (δExt ε) CExt w)
            (fun w => W.q w * (W.C i.1 w - W.δ i.1 * bFun W.δ W.C i.1 w) * 1 / SFun W.δ W.C w)
            (fun w _ =>
              (((tendsto_const_nhds.sub (Tendsto.const_mul (W.δ i.1) (ht_b_inl i.1 w))).const_mul (W.q w)).mul
                (ht_b_inr r w)).div (ht_S w) (ne_of_gt (W.S_pos w)))
        simpa [B] using h1.sub (ht_J_inl_inl i.1 W.ref)
    | inr r =>
      cases b with
      | inl j =>
        simp only [M, M₀, Matrix.reindex_apply, Matrix.submatrix_apply, JrFun,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, eSub, Equiv.coe_fn_symm_mk, ref']
        have h1 := ht_J_inr_any r (Sum.inl j.1)
        have h2 := ht_J_inr_any r (Sum.inl W.ref)
        simpa using h1.sub h2
      | inr s =>
        simp only [M, M₀, Matrix.reindex_apply, Matrix.submatrix_apply, JrFun,
          Matrix.fromBlocks_apply₂₂, Matrix.one_apply, eSub, Equiv.coe_fn_symm_mk, ref']
        have h1 := ht_J_inr_any r (Sum.inr s)
        have h2 := ht_J_inr_any r (Sum.inl W.ref)
        simpa [Sum.inr.injEq] using h1.sub h2
  have hdet_M₀ : M₀.det < 0 := by
    rw [show M₀.det = (JrFun W.δ W.q W.C W.ref).det by simp [M₀]]
    exact W.det_neg
  have ht_det : Tendsto (fun ε : ℝ => (M ε).det) (𝓝 0) (𝓝 M₀.det) := by
    have ht_mat : Tendsto M (𝓝 0) (𝓝 M₀) := tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ht_M a b
    exact (Continuous.tendsto (continuous_id.matrix_det) M₀).comp ht_mat
  have hev_neg : ∀ᶠ ε : ℝ in 𝓝 0, (M ε).det < 0 :=
    ht_det.eventually (Iio_mem_nhds hdet_M₀)
  have hpos_exists : ∃ ε : ℝ, 0 < ε ∧ (M ε).det < 0 := by
    rw [Metric.eventually_nhds_iff] at hev_neg
    obtain ⟨η, hη, hball⟩ := hev_neg
    refine ⟨η / 2, half_pos hη, hball ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hη)]
    linarith
  let ε₀ := Classical.choose hpos_exists
  have hε₀_pos : 0 < ε₀ := (Classical.choose_spec hpos_exists).1
  have hε₀_det : (M ε₀).det < 0 := (Classical.choose_spec hpos_exists).2
  have hδ'_pos : ∀ x : I ⊕ Fin d, 0 < δExt ε₀ x := by
    intro x; cases x with
    | inl i => exact W.δ_pos i
    | inr _ => exact hε₀_pos
  have hfeas' : ∀ (x : I ⊕ Fin d) (w : Ω), 0 < CExt x w + deltaNeg (δExt ε₀) x := by
    intro x w
    cases x with
    | inl i =>
      simp only [CExt, deltaNeg, hδ_sum ε₀, δExt]
      have h := W.feas i w
      simp only [deltaNeg] at h
      have hterm : 0 ≤ (d : ℝ) * ε₀ := mul_nonneg (Nat.cast_nonneg d) (le_of_lt hε₀_pos)
      linarith
    | inr r =>
      simp only [CExt, zero_add, deltaNeg, hδ_sum ε₀, δExt]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by intro h; subst h; exact r.elim0))
      nlinarith
  have hmc' : ∀ w : Ω, ∑ x : I ⊕ Fin d, CExt x w = 0 := by
    intro w
    rw [Fintype.sum_sum_type]
    simpa [CExt] using W.market_clearing w
  haveI : Nonempty (I ⊕ Fin d) := ⟨ref'⟩
  have hS' : ∀ w : Ω, 0 < SFun (δExt ε₀) CExt w := fun w => SFun_pos hδ'_pos hfeas' w
  exact
    { δ := δExt ε₀
      q := W.q
      C := CExt
      ref := ref'
      δ_pos := hδ'_pos
      q_pos := W.q_pos
      q_sum := W.q_sum
      feas := hfeas'
      market_clearing := hmc'
      zero_mean := by
        intro x; cases x with
        | inl i => exact W.zero_mean i
        | inr _ => simp [CExt]
      S_pos := hS'
      col_sum := fun j => JFun_col_sum_eq_zero _ _ _ hmc' (fun w => ne_of_gt (hS' w)) j
      det_neg := by
        have h := Matrix.det_reindex_self eSub (JrFun (δExt ε₀) W.q CExt ref')
        rw [← h]
        exact hε₀_det }

/-! ## Section 6: Normalization (`∑ i, δ i = 1`) and transport to `Fin n, Fin m` -/

/-- Rescaling `(δ, C)` by `c > 0` leaves `b`, `J`, and `det(Jr)` invariant while scaling `∑ δ` by `c`. -/
noncomputable def normalizeWitness [Nonempty I] (W : NegJacWitness I Ω) :
    { W' : NegJacWitness I Ω // ∑ i : I, W'.δ i = 1 } := by
  let s : ℝ := ∑ i : I, W.δ i
  have hs_pos : 0 < s := Finset.sum_pos (fun i _ => W.δ_pos i) Finset.univ_nonempty
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  let c : ℝ := s⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hs_pos
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  let δ' : I → ℝ := fun i => c * W.δ i
  let C' : I → Ω → ℝ := fun i w => c * W.C i w
  have hδ'_sum : ∑ i : I, δ' i = 1 := by
    simp only [δ', ← Finset.mul_sum]
    exact inv_mul_cancel₀ hs_ne
  have hneg_eq : ∀ i : I, deltaNeg δ' i = c * deltaNeg W.δ i := by
    intro i
    simp only [deltaNeg, δ', ← Finset.mul_sum]
    ring
  have hb_eq : ∀ i w, bFun δ' C' i w = bFun W.δ W.C i w := by
    intro i w
    simp only [bFun, C', hneg_eq]
    have hsum_eq : ∑ j : I, δ' j = c * ∑ j : I, W.δ j := by simp [δ', ← Finset.mul_sum]
    rw [hsum_eq, ← mul_add, ← mul_add, mul_div_mul_left _ _ hc_ne]
  have hS_eq : ∀ w, SFun δ' C' w = c * SFun W.δ W.C w := by
    intro w
    simp only [SFun, δ', hb_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_; intro i _; ring
  have hJ_eq : ∀ i j, JFun δ' W.q C' i j = JFun W.δ W.q W.C i j := by
    intro i j
    simp only [JFun, hb_eq, hS_eq]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro w _
    have hSw : SFun W.δ W.C w ≠ 0 := ne_of_gt (W.S_pos w)
    simp only [C', δ']
    field_simp [hc_ne, hSw]
  refine ⟨
    { δ := δ'
      q := W.q
      C := C'
      ref := W.ref
      δ_pos := fun i => mul_pos hc_pos (W.δ_pos i)
      q_pos := W.q_pos
      q_sum := W.q_sum
      feas := fun i w => by rw [hneg_eq, show C' i w + c * deltaNeg W.δ i = c * (W.C i w + deltaNeg W.δ i) by simp [C']; ring]; exact mul_pos hc_pos (W.feas i w)
      market_clearing := fun w => by simp [C', ← Finset.mul_sum, W.market_clearing w]
      zero_mean := fun i => by
        simp only [C']
        have h : ∑ w : Ω, W.q w * (c * W.C i w) = c * ∑ w : Ω, W.q w * W.C i w := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro w _; ring
        rw [h, W.zero_mean i, mul_zero]
      S_pos := fun w => by rw [hS_eq]; exact mul_pos hc_pos (W.S_pos w)
      col_sum := fun j => by simp_rw [hJ_eq]; exact W.col_sum j
      det_neg := by
        have hJr : JrFun δ' W.q C' W.ref = JrFun W.δ W.q W.C W.ref := by
          ext i j; simp only [JrFun]; rw [hJ_eq, hJ_eq]
        rw [hJr]; exact W.det_neg },
    hδ'_sum⟩

/-- Transport a witness along finite type equivalences `eI : I ≃ I'` and `eΩ : Ω ≃ Ω'`. -/
noncomputable def transportWitness {I' Ω' : Type*} [Fintype I'] [Fintype Ω'] [DecidableEq I']
    (W : NegJacWitness I Ω) (eI : I ≃ I') (eΩ : Ω ≃ Ω') :
    { W' : NegJacWitness I' Ω' // ∑ i', W'.δ i' = ∑ i, W.δ i ∧ W'.ref = eI W.ref } := by
  let δ' : I' → ℝ := fun i' => W.δ (eI.symm i')
  let q' : Ω' → ℝ := fun w' => W.q (eΩ.symm w')
  let C' : I' → Ω' → ℝ := fun i' w' => W.C (eI.symm i') (eΩ.symm w')
  let ref' : I' := eI W.ref
  have hδ_sum : ∑ i' : I', δ' i' = ∑ i : I, W.δ i :=
    Equiv.sum_comp eI.symm W.δ
  have hneg_eq : ∀ i' : I', deltaNeg δ' i' = deltaNeg W.δ (eI.symm i') := by
    intro i'; simp only [deltaNeg, δ', hδ_sum]
  have hb_eq : ∀ i' w', bFun δ' C' i' w' = bFun W.δ W.C (eI.symm i') (eΩ.symm w') := by
    intro i' w'; simp only [bFun, C', hneg_eq, hδ_sum]
  have hS_eq : ∀ w', SFun δ' C' w' = SFun W.δ W.C (eΩ.symm w') := by
    intro w'
    simp only [SFun, δ', hb_eq]
    exact Equiv.sum_comp eI.symm (fun i => W.δ i * bFun W.δ W.C i (eΩ.symm w'))
  have hJ_eq : ∀ i' j', JFun δ' q' C' i' j' = JFun W.δ W.q W.C (eI.symm i') (eI.symm j') := by
    intro i' j'
    simp only [JFun, q', C', δ', hb_eq, hS_eq]
    congr 1
    · have hiff : (i' = j') ↔ (eI.symm i' = eI.symm j') := (eI.symm.injective.eq_iff).symm
      rw [if_congr hiff]
      · exact Equiv.sum_comp eΩ.symm (fun w => W.q w * bFun W.δ W.C (eI.symm i') w)
      · rfl
    · exact Equiv.sum_comp eΩ.symm
        (fun w => W.q w * (W.C (eI.symm i') w - W.δ (eI.symm i') * bFun W.δ W.C (eI.symm i') w) *
          bFun W.δ W.C (eI.symm j') w / SFun W.δ W.C w)
  let eSub : {i : I // i ≠ W.ref} ≃ {i' : I' // i' ≠ ref'} :=
    { toFun := fun ⟨i, hi⟩ => ⟨eI i, fun h => hi (eI.injective (by simpa [ref'] using h))⟩
      invFun := fun ⟨i', hi'⟩ => ⟨eI.symm i', fun h => hi' (by simpa [ref'] using congrArg eI h)⟩
      left_inv := fun ⟨i, _⟩ => Subtype.ext (eI.symm_apply_apply i)
      right_inv := fun ⟨i', _⟩ => Subtype.ext (eI.apply_symm_apply i') }
  refine ⟨
    { δ := δ'
      q := q'
      C := C'
      ref := ref'
      δ_pos := fun i' => W.δ_pos (eI.symm i')
      q_pos := fun w' => W.q_pos (eΩ.symm w')
      q_sum := by simpa [q', W.q_sum] using Equiv.sum_comp eΩ.symm W.q
      feas := fun i' w' => by rw [hneg_eq]; exact W.feas (eI.symm i') (eΩ.symm w')
      market_clearing := fun w' => by
        simpa [C', W.market_clearing (eΩ.symm w')] using Equiv.sum_comp eI.symm (fun i => W.C i (eΩ.symm w'))
      zero_mean := fun i' => by
        simpa [q', C', W.zero_mean (eI.symm i')] using Equiv.sum_comp eΩ.symm (fun w => W.q w * W.C (eI.symm i') w)
      S_pos := fun w' => by rw [hS_eq]; exact W.S_pos (eΩ.symm w')
      col_sum := fun j' => by
        simp_rw [hJ_eq]
        simpa [W.col_sum (eI.symm j')] using Equiv.sum_comp eI.symm (fun i => JFun W.δ W.q W.C i (eI.symm j'))
      det_neg := by
        have hmat : (JrFun δ' q' C' ref').reindex eSub.symm eSub.symm = JrFun W.δ W.q W.C W.ref := by
          ext i j
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, JrFun, eSub,
            Equiv.symm_symm, Equiv.coe_fn_mk, ref']
          rw [hJ_eq, hJ_eq]
          simp [Equiv.symm_apply_apply]
        have h := Matrix.det_reindex_self eSub.symm (JrFun δ' q' C' ref')
        rw [← h, hmat]
        exact W.det_neg },
    hδ_sum, rfl⟩

end General

/-! ## Section 7: Headline theorem for ALL `n ≥ 4` and ALL `m = |Ω| ≥ 3` -/

/-- **Main Theorem (Anthropelos & Kardaras 2017, Sec. 3.4, p. 27 — all `n ≥ 4, |Ω| ≥ 3`):**
    For every `n ≥ 4` and every `m ≥ 3`, there exists a strictly interior, feasible Nash
    risk-sharing equilibrium `(δ, q, C)` on `Fin n` agents and `Fin m` states with:
    1. `∀ i, 0 < δ i` and `∑ i, δ i = 1`,
    2. `∀ w, 0 < q w` and `∑ w, q w = 1`,
    3. `∀ i w, 0 < C i w + δ_{-i}` (strict interior feasibility),
    4. `∀ w, ∑ i, C i w = 0` (market clearing),
    5. `∀ i, ∑ w, q w * C i w = 0` (exact Nash equilibrium condition `E_q[C_i] = 0`),
    6. `∀ j, ∑ i, J_{ij} = 0` (Jacobian preserves `Δ_n`),
    7. `det(Jr) < 0` (strictly negative restricted Jacobian determinant in the standard
       basis `e₀ - e_{n-1}, ..., e_{n-2} - e_{n-1}` of `Δ_n`). -/
theorem ak_all_n4_m3_counterexample (n m : ℕ) (hn : 4 ≤ n) (hm : 3 ≤ m) :
    ∃ (δ : Fin (n) → ℝ) (q : Fin m → ℝ) (C : Fin n → Fin m → ℝ) (ref : Fin n),
      (∀ i, 0 < δ i) ∧
      (∑ i, δ i = 1) ∧
      (∀ w, 0 < q w) ∧
      (∑ w, q w = 1) ∧
      (∀ i w, 0 < C i w + deltaNeg δ i) ∧
      (∀ w, ∑ i, C i w = 0) ∧
      (∀ i, ∑ w, q w * C i w = 0) ∧
      (∀ j, ∑ i, JFun δ q C i j = 0) ∧
      (JrFun δ q C ref).det < 0 := by
  let d : ℕ := n - 4
  let k : ℕ := m - 3
  have hd : 4 + d = n := Nat.add_sub_of_le hn
  have hk : 3 + k = m := Nat.add_sub_of_le hm
  let W1 := stateSplitLift baseWitness 0 k
  let W2 := agentExtendLift W1 d
  let ⟨W3, hW3_sum⟩ := normalizeWitness W2
  let eI : Fin 4 ⊕ Fin d ≃ Fin n :=
    finSumFinEquiv.trans (finCongr hd)
  let eΩ : Fin 3 ⊕ Fin k ≃ Fin m :=
    finSumFinEquiv.trans (finCongr hk)
  let ⟨W4, hW4_sum, _⟩ := transportWitness W3 eI eΩ
  exact ⟨W4.δ, W4.q, W4.C, W4.ref,
    W4.δ_pos, hW4_sum.trans hW3_sum, W4.q_pos, W4.q_sum,
    W4.feas, W4.market_clearing, W4.zero_mean, W4.col_sum, W4.det_neg⟩

end AKAllN4
