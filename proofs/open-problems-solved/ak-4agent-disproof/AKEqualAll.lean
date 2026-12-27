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

/-- **Main Theorem (Anthropelos & Kardaras 2017, Sec. 3.4, p. 27, all `n ≥ 4, |Ω| ≥ 3`):**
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

/-! # Equal risk tolerances: several equilibria for n >= 5 -/

namespace AKEqualAll

open AKAllN4
open scoped BigOperators

/-! ## Realisation: beliefs for which a witness solves (N1)-(N3) -/

/-- `C` solves the equilibrium conditions of the game `(δ, C*, Q*)` with multipliers `z`:
positive probabilities `Q*`, `C*` market clearing with `E_{Q*} C* = 0`, `∑ z = 0`, and `p` the
pricing measure, with (N1) the first-order condition, (N2) the density, (N3) zero price. -/
def IsEquilibrium {I Ω : Type*} [Fintype I] [Fintype Ω] (δ : I → ℝ) (Qs : Ω → ℝ)
    (Cs : I → Ω → ℝ) (z : I → ℝ) (C : I → Ω → ℝ) (p : Ω → ℝ) : Prop :=
  let M : Ω → ℝ := fun w =>
    ∑ j, δ j / (∑ k, δ k) * Real.log (1 + C j w / deltaNeg δ j)
  (∀ w, 0 < Qs w) ∧ (∑ w, Qs w = 1) ∧
  (∀ w, ∑ i, Cs i w = 0) ∧ (∀ i, ∑ w, Qs w * Cs i w = 0) ∧
  (∑ i, z i = 0) ∧
  (∀ i w, 0 < C i w + deltaNeg δ i) ∧ (∀ w, ∑ i, C i w = 0) ∧
  (∀ i w, C i w + δ i * Real.log (1 + C i w / deltaNeg δ i) = z i + Cs i w + δ i * M w) ∧
  (∀ w, p w = Qs w * Real.exp (-M w) / ∑ v, Qs v * Real.exp (-M v)) ∧
  (∀ i, ∑ w, p w * C i w = 0)

theorem exists_equilibrium {I Ω : Type*} [Fintype I] [Fintype Ω] [DecidableEq I] [Nonempty I]
    [Nonempty Ω] (W : NegJacWitness I Ω) :
    ∃ (Qs : Ω → ℝ) (Cs : I → Ω → ℝ) (z : I → ℝ), IsEquilibrium W.δ Qs Cs z W.C W.q := by
  have htot : (∑ k, W.δ k) ≠ 0 :=
    (Finset.sum_pos (fun i _ => W.δ_pos i) Finset.univ_nonempty).ne'
  set M : Ω → ℝ := fun w =>
    ∑ j, W.δ j / (∑ k, W.δ k) * Real.log (1 + W.C j w / deltaNeg W.δ j) with hM
  set Z : ℝ := ∑ w, W.q w * Real.exp (M w) with hZ
  have hZpos : 0 < Z :=
    Finset.sum_pos (fun w _ => mul_pos (W.q_pos w) (Real.exp_pos _)) Finset.univ_nonempty
  set Qs : Ω → ℝ := fun w => W.q w * Real.exp (M w) / Z with hQs
  set H : I → Ω → ℝ := fun i w =>
    W.C i w + W.δ i * (Real.log (1 + W.C i w / deltaNeg W.δ i) - M w) with hH
  set z : I → ℝ := fun i => ∑ w, Qs w * H i w with hz
  have hQs1 : ∑ w, Qs w = 1 := by
    simp only [hQs]
    rw [← Finset.sum_div, ← hZ, div_self hZpos.ne']
  have hHmc : ∀ w, ∑ i, H i w = 0 := by
    intro w
    have hMw : (∑ k, W.δ k) * M w =
        ∑ j, W.δ j * Real.log (1 + W.C j w / deltaNeg W.δ j) := by
      simp only [hM]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      field_simp
    simp only [hH, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, W.market_clearing w,
      zero_add]
    rw [← Finset.sum_mul, hMw, sub_self]
  have hz0 : ∑ i, z i = 0 := by
    simp only [hz]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hHmc, mul_zero, Finset.sum_const_zero]
  have hdens : ∀ w, Qs w * Real.exp (-M w) = W.q w / Z := by
    intro w
    have h1 : Real.exp (M w) * Real.exp (-M w) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc Qs w * Real.exp (-M w)
        = W.q w * (Real.exp (M w) * Real.exp (-M w)) / Z := by simp only [hQs]; ring
      _ = W.q w / Z := by rw [h1, mul_one]
  have hp : ∀ w, Qs w * Real.exp (-M w) / (∑ v, Qs v * Real.exp (-M v)) = W.q w := by
    intro w
    simp only [hdens]
    rw [← Finset.sum_div, W.q_sum]
    field_simp
  refine ⟨Qs, fun i w => H i w - z i, z, ?_⟩
  refine ⟨fun w => div_pos (mul_pos (W.q_pos w) (Real.exp_pos _)) hZpos, hQs1,
    ?_, ?_, hz0, W.feas, W.market_clearing, ?_, fun w => (hp w).symm, W.zero_mean⟩
  · intro w
    rw [Finset.sum_sub_distrib, hHmc, hz0, sub_self]
  · intro i
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hQs1, one_mul]
    simp only [hz, sub_self]
  · intro i w
    show W.C i w + W.δ i * Real.log (1 + W.C i w / deltaNeg W.δ i) =
      z i + (H i w - z i) + W.δ i * M w
    simp only [hH]; ring

/-- State splitting of a base witness to any larger number of states. -/
private lemma lift {n m₀ : ℕ} (W : NegJacWitness (Fin n) (Fin m₀)) (w₀ : Fin m₀) (m : ℕ)
    (hm : m₀ ≤ m) : ∃ W' : NegJacWitness (Fin n) (Fin m), W'.δ = W.δ := by
  have hk : m₀ + (m - m₀) = m := Nat.add_sub_of_le hm
  let W1 := stateSplitLift W w₀ (m - m₀)
  let e : Fin m₀ ⊕ Fin (m - m₀) ≃ Fin m := finSumFinEquiv.trans (finCongr hk)
  exact ⟨(transportWitness W1 (Equiv.refl (Fin n)) e).1, rfl⟩

private lemma finish {n m m₀ : ℕ} [NeZero n] (W : NegJacWitness (Fin n) (Fin m₀)) (w₀ : Fin m₀)
    (hm : m₀ ≤ m) (c : ℝ) (hc : ∀ i, W.δ i = c) :
    ∃ W' : NegJacWitness (Fin n) (Fin m), (∀ i, W'.δ i = c) ∧
      ∃ (Qs : Fin m → ℝ) (Cs : Fin n → Fin m → ℝ) (z : Fin n → ℝ),
        IsEquilibrium W'.δ Qs Cs z W'.C W'.q := by
  obtain ⟨W', h⟩ := lift W w₀ m hm
  have : Nonempty (Fin m) := ⟨Fin.castLE hm w₀⟩
  exact ⟨W', fun i => by rw [h]; exact hc i, exists_equilibrium W'⟩

/-- A witness from rational data: `W i ω = q ω * (C i ω + δ_{-i})`, and `L * U` equal to the
restricted Jacobian with `L` unit lower triangular and `U` upper triangular. -/
noncomputable def ofRat {n m : ℕ} (δ : Fin (n + 1) → ℚ) (W : Matrix (Fin (n + 1)) (Fin m) ℚ)
    (L U : Matrix (Fin n) (Fin n) ℚ)
    (hδ : ∀ i, 0 < δ i)
    (hq : ∀ w, 0 < (∑ i, W i w) / (n * ∑ i, δ i))
    (hqs : ∑ w, (∑ i, W i w) / (n * ∑ i, δ i) = 1)
    (hfeas : ∀ i w, 0 < W i w / ((∑ k, W k w) / (n * ∑ k, δ k)))
    (hmc : ∀ w, ∑ i, (W i w / ((∑ k, W k w) / (n * ∑ k, δ k)) - ((∑ k, δ k) - δ i)) = 0)
    (hzm : ∀ i, ∑ w, (∑ k, W k w) / (n * ∑ k, δ k) *
      (W i w / ((∑ k, W k w) / (n * ∑ k, δ k)) - ((∑ k, δ k) - δ i)) = 0)
    (hL : ∀ i j, (if j ≤ i then 0 else L i j) = 0)
    (hU : ∀ i j, (if i ≤ j then 0 else U i j) = 0)
    (hLU : ∀ i j, (∑ k, L i k * U k j) =
      let q : Fin m → ℚ := fun w => (∑ k, W k w) / (n * ∑ k, δ k)
      let C : Fin (n + 1) → Fin m → ℚ := fun a w => W a w / q w - ((∑ k, δ k) - δ a)
      let b : Fin (n + 1) → Fin m → ℚ := fun a w =>
        (C a w + ((∑ k, δ k) - δ a)) / (C a w + ∑ k, δ k)
      let J : Fin (n + 1) → Fin (n + 1) → ℚ := fun a c =>
        (if a = c then ∑ w, q w * b a w else 0) +
          ∑ w, q w * (C a w - δ a * b a w) * b c w / ∑ k, δ k * b k w
      J i.castSucc j.castSucc - J i.castSucc (Fin.last n))
    (hdet : (∏ i, L i i) * (∏ i, U i i) < 0) :
    NegJacWitness (Fin (n + 1)) (Fin m) := by
  let q : Fin m → ℚ := fun w => (∑ k, W k w) / (n * ∑ k, δ k)
  let C : Fin (n + 1) → Fin m → ℚ := fun a w => W a w / q w - ((∑ k, δ k) - δ a)
  let δR : Fin (n + 1) → ℝ := fun i => (δ i : ℝ)
  let qR : Fin m → ℝ := fun w => (q w : ℝ)
  let CR : Fin (n + 1) → Fin m → ℝ := fun i w => (C i w : ℝ)
  have hδR : ∀ i, 0 < δR i := fun i => by
    show (0 : ℝ) < (δ i : ℝ)
    exact_mod_cast hδ i
  have hfeasR : ∀ i w, 0 < CR i w + deltaNeg δR i := by
    intro i w
    have h : (0 : ℚ) < C i w + ((∑ k, δ k) - δ i) := by
      have := hfeas i w
      simpa [C, q] using this
    have h' := (Rat.cast_pos (K := ℝ)).mpr h
    simpa [CR, deltaNeg, δR] using h'
  have hmcR : ∀ w, ∑ i, CR i w = 0 := fun w => by
    have h : ∑ i, C i w = 0 := hmc w
    show ∑ i, ((C i w : ℚ) : ℝ) = 0
    exact_mod_cast h
  have hSR : ∀ w, 0 < SFun δR CR w := fun w => SFun_pos hδR hfeasR w
  have hbR : ∀ a w, bFun δR CR a w =
      (((C a w + ((∑ k, δ k) - δ a)) / (C a w + ∑ k, δ k) : ℚ) : ℝ) := by
    intro a w
    simp only [bFun, deltaNeg, δR, CR]
    push_cast
    rfl
  let J : Fin (n + 1) → Fin (n + 1) → ℚ := fun a c =>
    (if a = c then ∑ w, q w * ((C a w + ((∑ k, δ k) - δ a)) / (C a w + ∑ k, δ k)) else 0) +
      ∑ w, q w * (C a w - δ a * ((C a w + ((∑ k, δ k) - δ a)) / (C a w + ∑ k, δ k))) *
        ((C c w + ((∑ k, δ k) - δ c)) / (C c w + ∑ k, δ k)) /
          ∑ k, δ k * ((C k w + ((∑ k, δ k) - δ k)) / (C k w + ∑ k, δ k))
  have hJR : ∀ a c, JFun δR qR CR a c = (J a c : ℝ) := by
    intro a c
    simp only [JFun, SFun, hbR, J, qR, δR, CR]
    split_ifs <;> push_cast <;> rfl
  let Jr : Matrix (Fin n) (Fin n) ℚ := fun i j =>
    J i.castSucc j.castSucc - J i.castSucc (Fin.last n)
  have hJr : L * U = Jr := by
    ext i j
    rw [Matrix.mul_apply]
    exact hLU i j
  have hJrdet : Jr.det < 0 := by
    have hLd : L.det = ∏ i, L i i :=
      Matrix.det_of_isLowerTriangular L (fun i j h => (ite_eq_right (not_le.mpr h)).symm.trans (hL i j))
    have hUd : U.det = ∏ i, U i i :=
      Matrix.det_of_isUpperTriangular (fun i j h => (ite_eq_right (not_le.mpr h)).symm.trans (hU i j))
    rw [← hJr, Matrix.det_mul, hLd, hUd]
    exact hdet
  let e : Fin n ≃ {i : Fin (n + 1) // i ≠ Fin.last n} :=
    { toFun := fun i => ⟨i.castSucc, Fin.castSucc_ne_last i⟩
      invFun := fun i => i.1.castPred i.2
      left_inv := fun _ => Fin.castPred_castSucc
      right_inv := fun i => Subtype.ext (Fin.castSucc_castPred i.1 i.2) }
  have hdetR : (JrFun δR qR CR (Fin.last n)).det < 0 := by
    have hmat : (JrFun δR qR CR (Fin.last n)).submatrix e e = Jr.map (Rat.castHom ℝ) := by
      ext i j
      show JFun δR qR CR i.castSucc j.castSucc - JFun δR qR CR i.castSucc (Fin.last n) =
        ((Jr i j : ℚ) : ℝ)
      rw [hJR, hJR]
      simp only [Jr, Rat.cast_sub]
    have h1 := Matrix.det_submatrix_equiv_self e (JrFun δR qR CR (Fin.last n))
    rw [hmat] at h1
    have h2 : (Jr.map (Rat.castHom ℝ)).det = ((Jr.det : ℚ) : ℝ) :=
      (RingHom.map_det (Rat.castHom ℝ) Jr).symm
    rw [← h1, h2]
    exact_mod_cast hJrdet
  exact
    { δ := δR
      q := qR
      C := CR
      ref := Fin.last n
      δ_pos := hδR
      q_pos := fun w => by
        show (0 : ℝ) < (q w : ℝ)
        exact_mod_cast hq w
      q_sum := by
        have h : ∑ w, q w = 1 := hqs
        show ∑ w, ((q w : ℚ) : ℝ) = 1
        exact_mod_cast h
      feas := hfeasR
      market_clearing := hmcR
      zero_mean := fun i => by
        have h : ∑ w, q w * C i w = 0 := hzm i
        show ∑ w, ((q w : ℚ) : ℝ) * ((C i w : ℚ) : ℝ) = 0
        exact_mod_cast h
      S_pos := hSR
      col_sum := fun j => JFun_col_sum_eq_zero δR qR CR hmcR (fun w => (hSR w).ne') j
      det_neg := hdetR }

/-! ### Witness `E6`: `n = 6`, `m = 5` -/

def δE6 : Fin 6 → ℚ := ![1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 6]

def WE6 : Matrix (Fin 6) (Fin 5) ℚ :=
  !![3 / 100, 1 / 1200, 19 / 300, 443 / 600, 1 / 1200;
     1 / 1200, 13 / 240, 157 / 240, 13 / 240, 7 / 100;
     91 / 120, 11 / 300, 1 / 1200, 11 / 300, 1 / 1200;
     77 / 100, 1 / 50, 1 / 1200, 1 / 50, 9 / 400;
     3 / 100, 443 / 600, 19 / 300, 1 / 1200, 1 / 1200;
     19 / 200, 1 / 1200, 11 / 200, 1 / 1200, 409 / 600]

def LE6 : Matrix (Fin 5) (Fin 5) ℚ :=
  !![1, 0, 0, 0, 0;
     104327880645947119844737804182895311906257532361507837552187969415 / 1469077601211646333855574146018398876129056444654918448785850282283, 1, 0, 0, 0;
     -118108427106709884307602213429325775200696082927412476436577642951 / 1469077601211646333855574146018398876129056444654918448785850282283, -726177337902856113799918769795873406579544426155198624617639362431816005421841119092018 / 754831310105169988180615157826331824133187580007586986556522525992877479852513826198675, 1, 0, 0;
     -159483339662939281211813107629268068547912403665014114255100366771 / 1469077601211646333855574146018398876129056444654918448785850282283, -753504561650789748799918113260665849860056961574251153592400817087945151065575134724108 / 754831310105169988180615157826331824133187580007586986556522525992877479852513826198675, -80554527920796326742863116914121596833492043743539810044766701542837072841190480326784111349 / 34470391972197308508496723343160061175752349671497728282205523830154176787339093001938419102, 1, 0;
     112315981560779779128167634552607386283943475537586345998812324269 / 1469077601211646333855574146018398876129056444654918448785850282283, 877150830341153870605018009140405833600659958980611089427036841387166938256225333689672872 / 793327706920533657577826530875474747163980146587973922870905174818514231324992031334807425, 362287524767990670219147209563011801614490900906939486924979229831170158960349458382685197337951 / 36228381962779371242430056233661224295715719504744112424598005545492039803493386745037278476202, -1627355307503178741031334070012157127212272095073023817231853247335392390970668602295502552414329781 / 269641877496496434588277364664030866484140126970036034374298912973986491629925116594947611670226503, 1]

def UE6 : Matrix (Fin 5) (Fin 5) ℚ :=
  !![1469077601211646333855574146018398876129056444654918448785850282283 / 710622321254889500924487480782013218588601434919275080068647444400, 331962835749604445228927419456967380409539631979471779617777 / 352149980680868728064157412133764234513916194564272974397750, 68231793168821574256509422230057823398349698032719400066229 / 84842311947823199348275762614466749936943515601585457924400, 1597505347434588203229782564952682093355417412166329225749023 / 3139165542069458375886203216735269747666910077258661943202800, 112315981560779779128167634552607386283943475537586345998812324269 / 710622321254889500924487480782013218588601434919275080068647444400;
     0, 30193252404206799527224606313053272965327503200303479462260901039715099194100553047947 / 38345194472689133532336976070814755859269239529765993641293800088560042500042217187720, -968307602211143856653547973613537890350320193559431467193149673270611021989441986809 / 1095576984933975243781056459166135881693406843707599818322680002530286928572634776792, -965977616539033765163279967015450732936790921484248476809200581667520133707775495857 / 1095576984933975243781056459166135881693406843707599818322680002530286928572634776792, 1733045809740133167073108440512638286412888184990533153973687801712595813364716842347 / 12781731490896377844112325356938251953089746509921997880431266696186680833347405729240;
     0, 0, 441928102207657801390983632604616168919901918865355490797506715771207394709475551306902809 / 2569445779597998639766813997240833529349370522345826102238402678479754941417957064380289700, -2336746079219492247161133792686612116061234725377662517096275423918528450941156782141437429 / 5416669481314699835184094372561757169979754074134444215529605646524888795421639216801691800, -1004551362632038785646338249064333157089245877873987973114205458706921542053936871253396607 / 43568863219270411717785106909735872888967587118037920864042480200308888137087098048187521000;
     0, 0, 0, -256557447665553220350406626702217760689001072283573772002187357729768307925713717026591447830853 / 268869057383139006366274442076648477170868327437682280601203085875202578941244925415119668995600, -169120714091203684998193173664398973898709746490717968489072965497639429200925505170035375383543 / 1344345286915695031831372210383242385854341637188411403006015429376012894706224627075598344978000;
     0, 0, 0, 0, 46399942566773090502589866905265773088375287438551032559969006526278949331495514535280607858162594692 / 33705234687062054323534670583003858310517515871254504296787364121748311453740639574368451458778312875]

noncomputable def witnessE6 : NegJacWitness (Fin 6) (Fin 5) :=
  ofRat δE6 WE6 LE6 UE6
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-! ### Witness `E7`: `n = 7`, `m = 4` -/

def δE7 : Fin 7 → ℚ := ![1 / 7, 1 / 7, 1 / 7, 1 / 7, 1 / 7, 1 / 7, 1 / 7]

def WE7 : Matrix (Fin 7) (Fin 4) ℚ :=
  !![1521 / 17500, 3 / 35000, 681 / 17500, 25593 / 35000;
     3951 / 35000, 23127 / 35000, 417 / 5000, 3 / 35000;
     24951 / 35000, 363 / 8750, 3 / 35000, 1797 / 17500;
     3 / 35000, 1191 / 17500, 11511 / 17500, 4593 / 35000;
     87 / 1000, 3 / 35000, 1359 / 35000, 25593 / 35000;
     1521 / 17500, 3 / 35000, 681 / 17500, 25593 / 35000;
     2571 / 3500, 153 / 1250, 3 / 35000, 3 / 35000]

def LE7 : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1, 0, 0, 0, 0, 0;
     -107627362460525127240532812800352188627766071276947192878371721275147858044228913284786886301522618007889505 / 101719093658132549975349874272345849154616805829996442658162397501766705756913318300874926244118189725610824, 1, 0, 0, 0, 0;
     -1076659906007528242096356342491782006392368488015259296789435070751641322042206133032958908701377158614515 / 2574713010172007716361179219049013597018080328066609526495120968986409600700266605796664917269860404110152, -95472399782849545652524611454178204512404062920889697218719179563997590804587523943668777484154059923880889397415 / 114353546773363258728754094292731687240510776886168117135622137770626275064500862968310453924179097554281636661291, 1, 0, 0, 0;
     608435433130494869156519765677809600366799364014956518125134315722799700692364586303698998007616946765 / 1792975633824517908329511990981207240263287136536636160511922680352652925278737190666201195870376325982, 593079508495246808685899597036591273112048591145489308128419253923785601761063637373021893024504032963618330372 / 318533556471763951890679928392010270864932526145315089514267793232942270374654214396407949649523948619168904349, -40185781473897698809189905036396079320251765039513911649351565723560105517648592016160736681270877754551792143080906 / 162233249247506854776282298945791718844938959874206971136197214073479221805657576629620584524499016960941797287979863, 1, 0, 0;
     3709145282550863973743432778316663816937735292596919162524905820916527539164655758688966525011861037821 / 7171902535298071633318047963924828961053148546146544642047690721410611701114948762664804783481505303928, -35724121710739478151298242701270353570100388843572703319871006850523051930146954834876061256674785577508446863 / 318533556471763951890679928392010270864932526145315089514267793232942270374654214396407949649523948619168904349, 69370827130802076363936781488567221368299765990040870264206741513134839279246140955545029114333354501419144498480584 / 162233249247506854776282298945791718844938959874206971136197214073479221805657576629620584524499016960941797287979863, 159375450902294937946979777213130235572407773800158720705878887853024639130359205624458684567356229860010555568896347441 / 217466305680244282948123285183664071651472987080452387669774887686116449085446848586104773033918687978201215345671280209, 1, 0;
     463723015846879394003413972469355501265364681772743976613797507734791969567114664393692602711719860962 / 896487816912258954164755995490603620131643568268318080255961340176326462639368595333100597935188162991, -35623706474827383670855627874229732525613065453064619846408423816473296699031666902364909220276162296308055848 / 318533556471763951890679928392010270864932526145315089514267793232942270374654214396407949649523948619168904349, 69374995314923142662842838152463412780023158206368958994026103999123624645731325473970595306991467209584797042676744 / 162233249247506854776282298945791718844938959874206971136197214073479221805657576629620584524499016960941797287979863, 318832964605160341426219242672844069380879446167137562169711211236479188996136603965576134326341688511634820964133819099 / 434932611360488565896246570367328143302945974160904775339549775372232898170893697172209546067837375956402430691342560418, -61630265441857957529200972326496736333887515212445790706159797878103775418401010608705251253006072938298690042373791558362701923022 / 61457922205415106137182070866964803113080312486391487138967217226388443265374324446626622547809665251053395259118555858806681795667, 1]

def UE7 : Matrix (Fin 6) (Fin 6) ℚ :=
  !![2689463450736776862494267986471810860394930704804954240767884020528979387918105785999301793805564488973 / 1932377429911589398556199543633957095383343912975242401755922370946620917824397915001714580819045150000, -51282226628455573199837248709826575151285909768998886620686511976867 / 471244756506763385533978572552799571411813799297188552123583047660000, 325708120633863273065289385239809276355419975990236420821000411003717 / 790773083817462545096102828941847051842286909030559900942127697015000, 121877604461847285147260889873214740428938475441789504658681330403919259218966298768123 / 230646584000223923971107057579145964538424550006019285992667876964484984542735057580000, 83942455418235057086148782712962971097354049516236538197932443340404949192101782613451556042829 / 116594960787764276589248607696000315648965056067345080299558082858546795411218975816292042100000, 695584523770319091005120958704033251898047022659115964920696261602187954350671996590538904067579791443 / 966188714955794699278099771816978547691671956487621200877961185473310458912198957500857290409522575000;
     0, 955600669415291855672039785176030812594797578435945268542803379698826811123962643189223848948571845857506713047 / 2034381873162650999506997485446916983092336116599928853163247950035334115138266366017498524882363794512216480000, -15307198466917755316737716883859820427724438202117593495721764102572593450736427008979473860516062661901021141 / 101719093658132549975349874272345849154616805829996442658162397501766705756913318300874926244118189725610824000, 84048058620463652896279410958660426543413534486333007400972208934450292791809303977058518390499189754902211059 / 406876374632530199901399497089383396618467223319985770632649590007066823027653273203499704976472758902443296000, -1446184324485775255443307198936470013894078246715414790551108479598332307554682605386447196019275902661106928063 / 2034381873162650999506997485446916983092336116599928853163247950035334115138266366017498524882363794512216480000, -723109265044846971212295357778700109469464064402626313227634600250720845602671605768205752295898747604239792429 / 1017190936581325499753498742723458491546168058299964426581623975017667057569133183008749262441181897256108240000;
     0, 0, 486699747742520564328846896837375156534816879622620913408591642220437665416972729888861753573497050882825391863939589 / 1143535467733632587287540942927316872405107768861681171356221377706262750645008629683104539241790975542816366612910000, -33308827568879492964025554998093395823533777808899016552587572786325548836130973424605077233980515853726156902032661 / 45741418709345303491501637717092674896204310754467246854248855108250510025800345187324181569671639021712654664516400, -249916524531171584213126494863345520795081368392700421516662914806511355174493179074760791381059090187436851355875589 / 285883866933408146821885235731829218101276942215420292839055344426565687661252157420776134810447743885704091653227500, -999979940265333332654954041981877384161203794031109830753399596453375260545884484526572882912491112074743847437800111 / 1143535467733632587287540942927316872405107768861681171356221377706262750645008629683104539241790975542816366612910000;
     0, 0, 0, 652398917040732848844369855550992214954418961241357163009324663058349347256340545758314319101756063934603646037013840627 / 811166246237534273881411494728958594224694799371034855680986070367396109028287883148102922622495084804708986439899315000, 270616328317152237957793034143583648702181156705661242058150795633406976815136363514623653941936939351355306353062604179 / 202791561559383568470352873682239648556173699842758713920246517591849027257071970787025730655623771201177246609974828750, 63700046072190944591822232133981591579222597761168742548832563114341785332501133964119184047810830778121049799865885739 / 47715661543384369051847734984056387895570282315943226804763886492199771119311051949888407213087946164982881555288195000;
     0, 0, 0, 0, 184373766616245318411546212600894409339240937459174461416901651679165329796122973339879867643428995753160185777355667576420045387001 / 549660761145793199634373527920378708832332657985646663360214046687205945770868950327488161262789947528374900913189609897879602275000, -46269934740065803403312687939035386810165302461547747837664032892265280943181732104109004387533379462308218620945402137717818934839 / 137415190286448299908593381980094677208083164496411665840053511671801486442717237581872040315697486882093725228297402474469900568750;
     0, 0, 0, 0, 0, -1510961631761432969447263992222750704648820782601999226349461408746692721130003558170162386814265983875726509847665305388071401377347 / 614579222054151061371820708669648031130803124863914871389672172263884432653743244466266225478096652510533952591185558588066817956670000]

noncomputable def witnessE7 : NegJacWitness (Fin 7) (Fin 4) :=
  ofRat δE7 WE7 LE7 UE7
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def δE55 : Fin 5 → ℚ := ![1 / 5, 1 / 5, 1 / 5, 1 / 5, 1 / 5]
def WE55 : Matrix (Fin 5) (Fin 5) ℚ :=
  !![7 / 100, 1 / 1000, 1 / 1000, 7 / 100, 329 / 500;
     7 / 100, 329 / 500, 1 / 1000, 7 / 100, 1 / 1000;
     619 / 1000, 3 / 50, 3 / 50, 1 / 1000, 3 / 50;
     7 / 100, 1 / 1000, 329 / 500, 7 / 100, 1 / 1000;
     1 / 1000, 3 / 50, 3 / 50, 619 / 1000, 3 / 50]
def LE55 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, 0, 0, 0;
     -38033705632404509973 / 74670515999012432746, 1, 0, 0;
     267227530020657998400 / 410687837994568380103, 534455060041315996800 / 403004914032687150503, 1, 0;
     -38033705632404509973 / 74670515999012432746, -38033705632404509973 / 36636810366607922773, 0, 1]
def UE55 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![37335257999506216373 / 32234609296450456000, -38033705632404509973 / 64469218592900912000, 0, -38033705632404509973 / 64469218592900912000;
     0, 231923844717906572652510372757783 / 270389062597014452751449430368000, 0, -240766681129426370087904444208983 / 270389062597014452751449430368000;
     0, 0, 2909462893 / 1958416790, 677307768959073218565109539 / 292144307256005405706882245;
     0, 0, 0, -3540533476745594745112937 / 53117146773819164673978590]
noncomputable def witnessE55 : NegJacWitness (Fin 5) (Fin 5) :=
  ofRat δE55 WE55 LE55 UE55
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
private lemma δE6_eq : ∀ i, δE6 i = 1 / 6 := by decide +kernel
private lemma δE7_eq : ∀ i, δE7 i = 1 / 7 := by decide +kernel
private lemma δE55_eq : ∀ i, δE55 i = 1 / 5 := by decide +kernel

/-! ## The four-state family: `n = 4 k + r` agents (`k ≥ 2`, `r ≤ 3`)

Four types of `k` identical agents, `r` passive agents with `C = 0`, four equally likely states. -/

section Family

variable (k r : ℕ)

abbrev Ag (k r : ℕ) := (Fin 4 × Fin k) ⊕ Fin r

noncomputable def dd : ℝ := 1 / (4 * (k : ℝ) + r)
/-- The large value `u` of the partner state. -/
noncomputable def PP (ε : ℝ) : ℝ := 4 * (1 - dd k r) - 2 / 3 - ε
/-- `u` of type `t` in state `w`. -/
noncomputable def ty (ε : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![ε, PP k r ε, 1 / 3, 1 / 3], ![PP k r ε, ε, 1 / 3, 1 / 3],
    ![1 / 3, 1 / 3, ε, PP k r ε], ![1 / 3, 1 / 3, PP k r ε, ε]]
noncomputable def U (ε : ℝ) : Ag k r → Fin 4 → ℝ :=
  Sum.elim (fun a w => ty k r ε a.1 w) (fun _ _ => 1 - dd k r)
noncomputable def qq : Fin 4 → ℝ := fun _ => 1 / 4
noncomputable def CC (ε : ℝ) : Ag k r → Fin 4 → ℝ := fun i w => U k r ε i w - (1 - dd k r)
noncomputable def bb (ε : ℝ) (i : Ag k r) (w : Fin 4) : ℝ := U k r ε i w / (U k r ε i w + dd k r)

lemma n_pos (hk : 2 ≤ k) : (0 : ℝ) < 4 * (k : ℝ) + r := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have : (0 : ℝ) ≤ r := by positivity
  linarith
lemma dd_pos (hk : 2 ≤ k) : 0 < dd k r := div_pos one_pos (n_pos k r hk)
lemma dd_le (hk : 2 ≤ k) : dd k r ≤ 1 / 8 := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have : (0 : ℝ) ≤ r := by positivity
  unfold dd
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)
lemma dd_n (hk : 2 ≤ k) : dd k r * (4 * (k : ℝ) + r) = 1 := by
  have := (n_pos k r hk).ne'
  unfold dd; field_simp

lemma sum_dd (hk : 2 ≤ k) : ∑ _i : Ag k r, dd k r = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  push_cast
  exact dd_n k r hk

lemma dNeg (hk : 2 ≤ k) (i : Ag k r) : deltaNeg (fun _ => dd k r) i = 1 - dd k r := by
  simp only [deltaNeg, sum_dd k r hk]

lemma bFun_eq (hk : 2 ≤ k) (ε : ℝ) (i : Ag k r) (w : Fin 4) :
    bFun (fun _ => dd k r) (CC k r ε) i w = bb k r ε i w := by
  simp only [bFun, dNeg k r hk, sum_dd k r hk, CC, bb]
  congr 1 <;> ring

lemma feas_iff (hk : 2 ≤ k) (ε : ℝ) (i : Ag k r) (w : Fin 4) :
    CC k r ε i w + deltaNeg (fun _ => dd k r) i = U k r ε i w := by
  rw [dNeg k r hk, CC]; ring

lemma U_pos (hk : 2 ≤ k) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) (i : Ag k r) (w : Fin 4) :
    0 < U k r ε i w := by
  have hd := dd_le k r hk
  have hP : 0 < PP k r ε := by unfold PP; linarith
  have h2 : (0 : ℝ) < 1 / 3 := by norm_num
  have h3 : 0 < 1 - dd k r := by linarith
  rcases i with ⟨t, j⟩ | p
  · fin_cases t <;> fin_cases w <;> first | exact h0 | exact hP | exact h2
  · exact h3

lemma U_nonneg0 (hk : 2 ≤ k) (i : Ag k r) (w : Fin 4) : 0 ≤ U k r 0 i w := by
  have hd := dd_le k r hk
  have hP : 0 ≤ PP k r 0 := by unfold PP; linarith
  have h2 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have h3 : 0 ≤ 1 - dd k r := by linarith
  rcases i with ⟨t, j⟩ | p
  · fin_cases t <;> fin_cases w <;> first | exact le_refl (0 : ℝ) | exact hP | exact h2
  · exact h3

lemma ty_row (ε : ℝ) (w : Fin 4) : ∑ t, ty k r ε t w = 4 * (1 - dd k r) := by
  rw [Fin.sum_univ_four]
  fin_cases w <;> simp [ty, PP] <;> ring
lemma ty_col (ε : ℝ) (t : Fin 4) : ∑ w, ty k r ε t w = 4 * (1 - dd k r) := by
  rw [Fin.sum_univ_four]
  fin_cases t <;> simp [ty, PP] <;> ring

lemma market (_hk : 2 ≤ k) (ε : ℝ) (w : Fin 4) : ∑ i, CC k r ε i w = 0 := by
  have h : ∑ t, (ty k r ε t w - (1 - dd k r)) = 0 := by
    rw [Finset.sum_sub_distrib, ty_row]; simp; ring
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h1 : ∑ t : Fin 4, ∑ j : Fin k, CC k r ε (Sum.inl (t, j)) w = 0 := by
    have : ∀ t, ∑ j : Fin k, CC k r ε (Sum.inl (t, j)) w
        = (k : ℝ) * (ty k r ε t w - (1 - dd k r)) := by
      intro t; simp [CC, U]; ring
    simp only [this]
    rw [← Finset.mul_sum, h, mul_zero]
  have h2 : ∑ p : Fin r, CC k r ε (Sum.inr p) w = 0 := by simp [CC, U]
  rw [h1, h2, add_zero]

lemma zmean (ε : ℝ) (i : Ag k r) : ∑ w, qq w * CC k r ε i w = 0 := by
  rcases i with ⟨t, j⟩ | p
  · simp only [qq, CC, U, Sum.elim_inl, ← Finset.mul_sum, Finset.sum_sub_distrib, ty_col]
    simp; ring
  · simp [CC, U]

/-! ### The limit point `ε = 0` -/

noncomputable def xx : ℝ := PP k r 0 / (PP k r 0 + dd k r)
noncomputable def yy : ℝ := (1 / 3) / (1 / 3 + dd k r)
noncomputable def b0 : ℝ := 1 - dd k r
noncomputable def TT : ℝ := xx k r + 2 * yy k r
noncomputable def SS : ℝ := dd k r * (k * TT k r + r * b0 k r)

noncomputable def bt : Fin 4 → Fin 4 → ℝ :=
  ![![0, xx k r, yy k r, yy k r], ![xx k r, 0, yy k r, yy k r],
    ![yy k r, yy k r, 0, xx k r], ![yy k r, yy k r, xx k r, 0]]
/-- `g = u * b` for the types. -/
noncomputable def gt : Fin 4 → Fin 4 → ℝ :=
  ![![0, PP k r 0 * xx k r, yy k r / 3, yy k r / 3], ![PP k r 0 * xx k r, 0, yy k r / 3, yy k r / 3],
    ![yy k r / 3, yy k r / 3, 0, PP k r 0 * xx k r],
    ![yy k r / 3, yy k r / 3, PP k r 0 * xx k r, 0]]

lemma PP_pos (hk : 2 ≤ k) : 0 < PP k r 0 := by
  have := dd_le k r hk
  unfold PP; linarith
lemma xx_pos (hk : 2 ≤ k) : 0 < xx k r := by
  have := PP_pos k r hk
  have := dd_pos k r hk
  unfold xx; positivity
lemma yy_pos (hk : 2 ≤ k) : 0 < yy k r := by
  have := dd_pos k r hk
  unfold yy; positivity
lemma TT_pos (hk : 2 ≤ k) : 0 < TT k r := by
  have h1 := xx_pos k r hk
  have h2 := yy_pos k r hk
  unfold TT; linarith
lemma b0_pos (hk : 2 ≤ k) : 0 < b0 k r := by
  have := dd_le k r hk
  unfold b0; linarith
lemma SS_pos (hk : 2 ≤ k) : 0 < SS k r := by
  have := dd_pos k r hk
  have := TT_pos k r hk
  have := b0_pos k r hk
  have : (0 : ℝ) < k := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  unfold SS; positivity

lemma bb_inl (t : Fin 4) (j : Fin k) (w : Fin 4) : bb k r 0 (Sum.inl (t, j)) w = bt k r t w := by
  fin_cases t <;> fin_cases w <;> simp [bb, U, ty, bt, xx, yy]
lemma bb_inr (p : Fin r) (w : Fin 4) : bb k r 0 (Sum.inr p) w = b0 k r := by
  simp [bb, U, b0]

lemma sum_bt (t : Fin 4) : ∑ w, bt k r t w = TT k r := by
  rw [Fin.sum_univ_four]
  fin_cases t <;> simp [bt, TT] <;> ring

lemma ty_sub (hk : 2 ≤ k) (t w : Fin 4) :
    ty k r 0 t w - dd k r * bt k r t w = gt k r t w := by
  have h1 : PP k r 0 + dd k r ≠ 0 := by
    have := PP_pos k r hk; have := dd_pos k r hk; positivity
  have h2 : (1 / 3 : ℝ) + dd k r ≠ 0 := by
    have := dd_pos k r hk; positivity
  have hx : PP k r 0 - dd k r * xx k r = PP k r 0 * xx k r := by
    unfold xx; field_simp; ring
  have hy : 1 / 3 - dd k r * yy k r = yy k r / 3 := by
    have e : yy k r * (1 / 3 + dd k r) = 1 / 3 := div_mul_cancel₀ _ h2
    linear_combination (-1 : ℝ) * e
  have h0 : (0 : ℝ) - dd k r * 0 = 0 := by ring
  fin_cases t <;> fin_cases w <;> first | exact h0 | exact hx | exact hy

lemma S_eq (hk : 2 ≤ k) (w : Fin 4) : SFun (fun _ => dd k r) (CC k r 0) w = SS k r := by
  have h : ∑ t, bt k r t w = TT k r := by
    rw [Fin.sum_univ_four]
    fin_cases w <;> simp [bt, TT] <;> ring
  simp only [SFun, bFun_eq k r hk]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [bb_inl, bb_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : ∑ t : Fin 4, (k : ℝ) * (dd k r * bt k r t w) = dd k r * (k * TT k r) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, h]; ring
  rw [h1, SS]; ring

noncomputable def JJ (i j : Ag k r) : ℝ := JFun (fun _ => dd k r) qq (CC k r 0) i j

/-- Type-level cross term. -/
noncomputable def MM (t s : Fin 4) : ℝ :=
  (∑ w, gt k r t w * bt k r s w - (1 - dd k r) * TT k r) / (4 * SS k r)

lemma JJ_gen (hk : 2 ≤ k) (i j : Ag k r) :
    JJ k r i j = (if i = j then ∑ w, qq w * bb k r 0 i w else 0) +
      (∑ w, (CC k r 0 i w - dd k r * bb k r 0 i w) * bb k r 0 j w) / (4 * SS k r) := by
  unfold JJ JFun
  simp only [bFun_eq k r hk, S_eq k r hk]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  unfold qq; ring

lemma beta_inl (t : Fin 4) (j : Fin k) : ∑ w, qq w * bb k r 0 (Sum.inl (t, j)) w = TT k r / 4 := by
  simp only [bb_inl, qq, ← Finset.mul_sum, sum_bt]; ring
lemma beta_inr (p : Fin r) : ∑ w, qq w * bb k r 0 (Sum.inr p) w = b0 k r := by
  simp only [bb_inr, qq, Fin.sum_univ_four]; ring

lemma diff_inl (hk : 2 ≤ k) (t : Fin 4) (j : Fin k) (w : Fin 4) :
    CC k r 0 (Sum.inl (t, j)) w - dd k r * bb k r 0 (Sum.inl (t, j)) w
      = gt k r t w - (1 - dd k r) := by
  rw [bb_inl, ← ty_sub k r hk]; simp [CC, U]; ring
lemma diff_inr (p : Fin r) (w : Fin 4) :
    CC k r 0 (Sum.inr p) w - dd k r * bb k r 0 (Sum.inr p) w = -(dd k r * b0 k r) := by
  rw [bb_inr]; simp [CC, U]

lemma J_ss (hk : 2 ≤ k) (t s : Fin 4) (i j : Fin k) :
    JJ k r (Sum.inl (t, i)) (Sum.inl (s, j)) =
      (if (Sum.inl (t, i) : Ag k r) = Sum.inl (s, j) then TT k r / 4 else 0) + MM k r t s := by
  rw [JJ_gen k r hk, beta_inl]
  congr 1
  simp only [diff_inl k r hk]
  simp only [bb_inl, MM, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_bt]

/-- `h = δ b0 T / (4 S)`. -/
noncomputable def hh : ℝ := dd k r * b0 k r * TT k r / (4 * SS k r)

lemma J_ps (hk : 2 ≤ k) (p : Fin r) (s : Fin 4) (j : Fin k) :
    JJ k r (Sum.inr p) (Sum.inl (s, j)) = -hh k r := by
  rw [JJ_gen k r hk]
  simp only [reduceCtorEq, ite_false, zero_add, diff_inr]
  simp only [bb_inl, ← Finset.mul_sum, sum_bt, hh]
  ring

lemma J_pp (hk : 2 ≤ k) (p p' : Fin r) :
    JJ k r (Sum.inr p) (Sum.inr p') =
      (if p = p' then b0 k r else 0) - dd k r * b0 k r * b0 k r / SS k r := by
  rw [JJ_gen k r hk, beta_inr]
  simp only [diff_inr]
  simp only [bb_inr, Sum.inr.injEq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have := (SS_pos k r hk).ne'
  push_cast
  field_simp
  ring

lemma sum_gt (hk : 2 ≤ k) (t : Fin 4) :
    ∑ w, gt k r t w = 4 * (1 - dd k r) - dd k r * TT k r := by
  simp only [← ty_sub k r hk, Finset.sum_sub_distrib, ← Finset.mul_sum, ty_col, sum_bt]

lemma J_sp (hk : 2 ≤ k) (t : Fin 4) (i : Fin k) (p : Fin r) :
    JJ k r (Sum.inl (t, i)) (Sum.inr p) = -hh k r := by
  rw [JJ_gen k r hk]
  simp only [reduceCtorEq, ite_false, zero_add, diff_inl k r hk]
  simp only [bb_inr, ← Finset.sum_mul,
    Finset.sum_sub_distrib, sum_gt k r hk, hh, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-! ### Eigenvalues -/

noncomputable def l1 : ℝ := TT k r / 4 + k * (MM k r 0 0 + MM k r 0 1 - 2 * MM k r 0 2)
noncomputable def l2 : ℝ := TT k r / 4 + k * (MM k r 0 0 - MM k r 0 1)
noncomputable def sig : ℝ := TT k r * b0 k r / (4 * SS k r)

lemma MM_00 : MM k r 0 0 = (PP k r 0 * xx k r * xx k r + 2 / 3 * yy k r * yy k r
    - (1 - dd k r) * TT k r) / (4 * SS k r) := by
  unfold MM; rw [Fin.sum_univ_four]; simp [gt, bt]; ring
lemma MM_01 : MM k r 0 1 = (2 / 3 * yy k r * yy k r - (1 - dd k r) * TT k r) / (4 * SS k r) := by
  unfold MM; rw [Fin.sum_univ_four]; simp [gt, bt]; ring
lemma MM_02 : MM k r 0 2 = (xx k r * yy k r * (PP k r 0 + 1 / 3)
    - (1 - dd k r) * TT k r) / (4 * SS k r) := by
  unfold MM; rw [Fin.sum_univ_four]; simp [gt, bt]; ring

lemma l2_pos (hk : 2 ≤ k) : 0 < l2 k r := by
  have h : l2 k r = TT k r / 4 + k * (PP k r 0 * xx k r * xx k r / (4 * SS k r)) := by
    unfold l2; rw [MM_00, MM_01]; ring
  have := TT_pos k r hk
  have := PP_pos k r hk
  have := xx_pos k r hk
  have := SS_pos k r hk
  rw [h]; positivity

/-- The sign condition for `n ≥ 12`. -/
lemma key_large (t : ℝ) (ht : 0 ≤ t) (d x y : ℝ) (hd : d = 1 / (t + 12))
    (hx : x = (10 / 3 - 4 * d) / (10 / 3 - 4 * d + d)) (hy : y = (1 / 3) / (1 / 3 + d)) :
    d * (x + 2 * y + 1) * (x + 2 * y)
      + (x - 2 * y) * ((10 / 3 - 4 * d) * x - 2 / 3 * y) < 0 := by
  have hx' : x = (10 * t + 108) / (10 * t + 111) := by
    rw [hx, hd]
    have h1 : t + 12 ≠ 0 := by positivity
    have h2 : 10 / 3 - 4 * (1 / (t + 12)) + 1 / (t + 12) = (10 * t + 111) / (3 * (t + 12)) := by
      field_simp; ring
    have h3 : 10 / 3 - 4 * (1 / (t + 12)) = (10 * t + 108) / (3 * (t + 12)) := by
      field_simp; ring
    have h4 : 10 * t + 111 ≠ 0 := by positivity
    rw [h2, h3]; field_simp
  have hy' : y = (t + 12) / (t + 15) := by
    rw [hy, hd]
    have h1 : t + 12 ≠ 0 := by positivity
    have h4 : t + 15 ≠ 0 := by positivity
    have h2 : (1 / 3 : ℝ) + 1 / (t + 12) = (t + 15) / (3 * (t + 12)) := by
      field_simp; ring
    rw [h2]; field_simp
  have hP : 10 / 3 - 4 * d = (10 * t + 108) / (3 * (t + 12)) := by
    rw [hd]
    have h1 : t + 12 ≠ 0 := by positivity
    field_simp; ring
  have h1 : t + 12 ≠ 0 := by positivity
  have h4 : t + 15 ≠ 0 := by positivity
  have h5 : 10 * t + 111 ≠ 0 := by positivity
  have key : d * (x + 2 * y + 1) * (x + 2 * y)
      + (x - 2 * y) * ((10 / 3 - 4 * d) * x - 2 / 3 * y)
      = -(80 * t ^ 3 + 2142 * t ^ 2 + 17856 * t + 43740)
        / (3 * (t + 12) * (t + 15) * (10 * t + 111)) := by
    rw [hP, hx', hy', hd]
    field_simp
    ring
  rw [key]
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have : 0 < 80 * t ^ 3 + 2142 * t ^ 2 + 17856 * t + 43740 := by positivity
  linarith

lemma l1_neg (hk : 2 ≤ k) (hr : r ≤ 3) : l1 k r < 0 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hr' : (r : ℝ) ≤ 3 := by exact_mod_cast hr
  have hS := SS_pos k r hk
  have hT := TT_pos k r hk
  have h : l1 k r = (SS k r * TT k r
      + k * ((xx k r - 2 * yy k r) * (PP k r 0 * xx k r - 2 / 3 * yy k r))) / (4 * SS k r) := by
    have := hS.ne'
    unfold l1; rw [MM_00, MM_01, MM_02]
    field_simp
    simp only [TT]; ring
  rw [h]
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have hP : PP k r 0 = 10 / 3 - 4 * dd k r := by unfold PP; ring
  rcases Nat.lt_or_ge k 3 with h3 | h3
  · have h2 : k = 2 := by omega
    subst h2
    interval_cases r <;> norm_num [SS, TT, xx, yy, b0, PP, dd]
  · have h3' : (3 : ℝ) ≤ k := by exact_mod_cast h3
    have h12 : (0 : ℝ) ≤ 4 * k + r - 12 := by
      have : (0 : ℝ) ≤ r := by positivity
      linarith
    have H := key_large _ h12 (dd k r) (xx k r) (yy k r) (by unfold dd; ring_nf)
      (by unfold xx; rw [hP]) rfl
    rw [← hP] at H
    have hrb : (r : ℝ) * b0 k r ≤ k * 1 := by
      have h1 : b0 k r ≤ 1 := by
        have := dd_pos k r hk
        unfold b0; linarith
      have := b0_pos k r hk
      calc (r : ℝ) * b0 k r ≤ 3 * 1 := mul_le_mul hr' h1 this.le (by norm_num)
        _ ≤ k * 1 := by linarith
    have hSle : SS k r ≤ k * (dd k r * (TT k r + 1)) := by
      have := dd_pos k r hk
      unfold SS
      nlinarith [mul_le_mul_of_nonneg_left hrb this.le]
    have h1 := mul_le_mul_of_nonneg_right hSle hT.le
    have h2 := mul_neg_of_pos_of_neg (show (0 : ℝ) < k by linarith) H
    unfold TT at h1 h2 ⊢
    nlinarith

/-! ### Eigenvectors -/

section Vectors
variable (hk : 2 ≤ k)

def i0 : Fin k := ⟨0, by omega⟩
def ref : Ag k r := Sum.inl (0, i0 k hk)

noncomputable def Vt : Fin 4 → Fin 4 → ℝ :=
  ![![0, 0, 0, 0], ![1, 1, -1, -1], ![1, -1, 0, 0], ![0, 0, 1, -1]]

noncomputable def vv : Ag k r → Ag k r → ℝ :=
  Sum.elim
    (fun a => if a.2 = i0 k hk then Sum.elim (fun b => Vt a.1 b.1) (fun _ => 0)
      else Pi.single (Sum.inl a) 1 - Pi.single (Sum.inl (a.1, i0 k hk)) 1)
    (fun p => if h : (p : ℕ) = 0 then Sum.elim (fun _ => (r : ℝ)) (fun _ => -4 * (k : ℝ))
      else Pi.single (Sum.inr p) 1 - Pi.single (Sum.inr ⟨0, by have := p.isLt; omega⟩) 1)

noncomputable def ev : Ag k r → ℝ :=
  Sum.elim
    (fun a => if a.2 = i0 k hk then ![0, l1 k r, l2 k r, l2 k r] a.1 else TT k r / 4)
    (fun p => if (p : ℕ) = 0 then sig k r else b0 k r)

lemma sum_vt (s : Fin 4) (_hs : True) : ∑ t, Vt s t = 0 := by
  rw [Fin.sum_univ_four]
  fin_cases s <;> simp [Vt]

lemma sum_type (f : Fin 4 → ℝ) : ∑ b : Fin 4 × Fin k, f b.1 = k * ∑ t, f t := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  simp

lemma vv_sum (j : Ag k r) : ∑ i, vv k r hk j i = 0 := by
  rcases j with a | p
  · simp only [vv, Sum.elim_inl]
    split_ifs
    · rw [Fintype.sum_sum_type]
      simp [sum_type k (Vt a.1), sum_vt]
    · simp [Finset.sum_sub_distrib]
  · simp only [vv, Sum.elim_inr]
    split_ifs
    · rw [Fintype.sum_sum_type]
      simp; ring
    · simp [Finset.sum_sub_distrib]

lemma sum_single (f : Ag k r → ℝ) (a c : Ag k r) :
    ∑ x, f x * (Pi.single a 1 - Pi.single c 1 : Ag k r → ℝ) x = f a - f c := by
  simp [mul_sub, Finset.sum_sub_distrib, Pi.single_apply]

lemma Jv (j i : Ag k r) (hj : j ≠ ref k r hk) :
    ∑ c, JJ k r i c * vv k r hk j c = ev k r hk j * vv k r hk j i := by
  have hS := (SS_pos k r hk).ne'
  rcases j with ⟨s, m⟩ | p
  · by_cases hm : m = i0 k hk
    · subst hm
      have hs : s ≠ 0 := by
        intro h; apply hj; rw [h]; rfl
      simp only [vv, ev, Sum.elim_inl, ite_true]
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
      rcases i with ⟨t, n⟩ | p
      · simp only [J_ss k r hk, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
          Sum.inl.injEq, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Sum.elim_inl]
        rw [sum_type k (fun c => MM k r t c * Vt s c), Fin.sum_univ_four]
        have e1 : MM k r 1 0 = MM k r 0 1 ∧ MM k r 1 1 = MM k r 0 0 ∧ MM k r 1 2 = MM k r 0 2 ∧
            MM k r 1 3 = MM k r 0 2 ∧ MM k r 0 3 = MM k r 0 2 ∧
            MM k r 2 0 = MM k r 0 2 ∧ MM k r 2 1 = MM k r 0 2 ∧ MM k r 2 2 = MM k r 0 0 ∧
            MM k r 2 3 = MM k r 0 1 ∧ MM k r 3 0 = MM k r 0 2 ∧ MM k r 3 1 = MM k r 0 2 ∧
            MM k r 3 2 = MM k r 0 1 ∧ MM k r 3 3 = MM k r 0 0 := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            (unfold MM; congr 2; simp only [Fin.sum_univ_four]; first | (simp [gt, bt]; done) | (simp [gt, bt]; ring))
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := e1
        fin_cases s
        · exact absurd rfl hs
        all_goals
          (fin_cases t <;> simp [Vt, l1, l2, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] <;> ring_nf <;> simp)
      · simp only [J_ps k r hk, Sum.elim_inr, mul_zero]
        rw [sum_type k (fun c => -hh k r * Vt s c), ← Finset.mul_sum, sum_vt s trivial]
        ring
    · simp only [vv, ev, Sum.elim_inl, ite_eq_right hm, sum_single]
      rcases i with ⟨t, n⟩ | p
      · rw [J_ss k r hk, J_ss k r hk]
        simp only [Pi.sub_apply, Pi.single_apply]
        have hex : (Sum.inl (t, n) : Ag k r) = Sum.inl (s, m) →
            (Sum.inl (t, n) : Ag k r) = Sum.inl (s, i0 k hk) → False :=
          fun a b => hm (Prod.mk.inj (Sum.inl.inj (a.symm.trans b))).2
        by_cases h1 : (Sum.inl (t, n) : Ag k r) = Sum.inl (s, m)
        · have h2 := hex h1
          rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1, ite_eq_right h2]; ring
        · by_cases h2 : (Sum.inl (t, n) : Ag k r) = Sum.inl (s, i0 k hk)
          · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]; ring
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]; ring
      · rw [J_ps k r hk, J_ps k r hk]; simp
  · by_cases hp : (p : ℕ) = 0
    · simp only [vv, ev, Sum.elim_inr, dite_eq_left hp, ite_eq_left hp]
      have hr0 : 0 < r := by have := p.isLt; omega
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      have hSS : SS k r = dd k r * (k * TT k r + r * b0 k r) := rfl
      have hdn := dd_n k r hk
      rcases i with ⟨t, n⟩ | p'
      · have e : ∑ s, MM k r t s = -(dd k r * TT k r * TT k r) / (4 * SS k r) := by
          unfold MM
          rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_comm]
          have hcol : ∀ w, ∑ s, bt k r s w = TT k r := by
            intro w
            rw [Fin.sum_univ_four]
            fin_cases w <;> simp [bt, TT] <;> ring
          simp only [← Finset.mul_sum, hcol]
          rw [← Finset.sum_mul, sum_gt k r hk]
          simp; ring
        simp only [J_ss k r hk, J_sp k r hk, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
          Sum.inl.injEq, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Sum.elim_inl]
        rw [sum_type k (fun c => MM k r t c * (r : ℝ)), ← Finset.sum_mul, e]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sig, hh]
        field_simp
        rw [hSS]
        linear_combination (TT k r * b0 k r) * hdn
      · simp only [J_ps k r hk, J_pp k r hk, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true, Sum.elim_inr, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, Fintype.card_prod, nsmul_eq_mul, sig, hh]
        push_cast
        field_simp
        rw [hSS]
        linear_combination (-(TT k r * b0 k r)) * hdn
    · simp only [vv, ev, Sum.elim_inr, dite_eq_right hp, ite_eq_right hp, sum_single]
      rcases i with ⟨t, n⟩ | p'
      · rw [J_sp k r hk, J_sp k r hk]; simp
      · rw [J_pp k r hk, J_pp k r hk]
        simp only [Pi.sub_apply, Pi.single_apply, Sum.inr.injEq]
        have hp0 : p ≠ (⟨0, by have := p.isLt; omega⟩ : Fin r) := by simpa [Fin.ext_iff] using hp
        by_cases h1 : p' = p
        · have h2 : p' ≠ (⟨0, by have := p.isLt; omega⟩ : Fin r) := h1 ▸ hp0
          rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1, ite_eq_right h2]; ring
        · by_cases h2 : p' = (⟨0, by have := p.isLt; omega⟩ : Fin r)
          · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]; ring
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]; ring

lemma indep (y : Ag k r → ℝ) (hyref : y (ref k r hk) = 0)
    (hrow : ∀ i, i ≠ ref k r hk → ∑ j, vv k r hk j i * y j = 0) : ∀ j, y j = 0 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  -- passive agents
  have hpass : ∀ p : Fin r, y (Sum.inr p) = 0 := by
    intro p0'
    have hr0 : 0 < r := by have := p0'.isLt; omega
    set z : ℝ := y (Sum.inr ⟨0, hr0⟩) with hz
    have hzero : ∀ (a : Fin 4 × Fin k) (p : Fin r), vv k r hk (Sum.inl a) (Sum.inr p) = 0 := by
      intro a p
      simp only [vv, Sum.elim_inl]
      split_ifs <;> simp
    have hrowp : ∀ p : Fin r, ∑ q, vv k r hk (Sum.inr q) (Sum.inr p) * y (Sum.inr q) = 0 := by
      intro p
      have h := hrow (Sum.inr p) (by simp [ref])
      rw [Fintype.sum_sum_type] at h
      simpa [hzero] using h
    have hsplit : ∀ q p : Fin r, vv k r hk (Sum.inr q) (Sum.inr p) =
        (if p = q then (if (q : ℕ) = 0 then 0 else 1) else 0)
          - (if (q : ℕ) = 0 then 0 else if (p : ℕ) = 0 then 1 else 0)
          + (if q = ⟨0, hr0⟩ then -4 * (k : ℝ) else 0) := by
      intro q p
      have hq0 : q = ⟨0, hr0⟩ ↔ (q : ℕ) = 0 := by simp [Fin.ext_iff]
      have hp0 : p = ⟨0, hr0⟩ ↔ (p : ℕ) = 0 := by simp [Fin.ext_iff]
      by_cases hq : (q : ℕ) = 0
      · simp [vv, hq, hq0]
      · simp [vv, hq, hq0, Pi.single_apply, hp0]
    have hother : ∀ p : Fin r, (p : ℕ) ≠ 0 → y (Sum.inr p) = 4 * k * z := by
      intro p hp
      have h := hrowp p
      have e : ∀ q : Fin r, vv k r hk (Sum.inr q) (Sum.inr p) * y (Sum.inr q)
          = (if p = q then y (Sum.inr q) else 0)
            + (if q = ⟨0, hr0⟩ then -4 * (k : ℝ) * y (Sum.inr q) else 0) := by
        intro q
        rw [hsplit]
        by_cases hpq : p = q
        · have hq : (q : ℕ) ≠ 0 := by rw [← hpq]; exact hp
          have : q ≠ ⟨0, hr0⟩ := by simpa [Fin.ext_iff] using hq
          simp [hpq, hq, this]
        · simp [hpq, hp, ite_mul]
      simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true] at h
      rw [← hz] at h
      linarith
    have hz0 : z = 0 := by
      have hsum : ∑ p : Fin r, ∑ q, vv k r hk (Sum.inr q) (Sum.inr p) * y (Sum.inr q) = 0 :=
        Finset.sum_eq_zero (fun p _ => hrowp p)
      rw [Finset.sum_comm] at hsum
      have hcol : ∀ q : Fin r, ∑ p, vv k r hk (Sum.inr q) (Sum.inr p)
          = if q = ⟨0, hr0⟩ then -4 * (k : ℝ) * r else 0 := by
        intro q
        by_cases hq : (q : ℕ) = 0
        · have : q = ⟨0, hr0⟩ := by simpa [Fin.ext_iff] using hq
          simp [vv, this]; ring
        · have : q ≠ ⟨0, hr0⟩ := by simpa [Fin.ext_iff] using hq
          simp [vv, hq, this, Finset.sum_sub_distrib, Pi.single_apply]
      simp only [← Finset.sum_mul, hcol, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true] at hsum
      rw [← hz] at hsum
      have hr' : (0 : ℝ) < r := by exact_mod_cast hr0
      have : -4 * (k : ℝ) * r ≠ 0 := by
        have : 0 < 4 * (k : ℝ) * r := by positivity
        intro h; linarith
      exact (mul_eq_zero.mp hsum).resolve_left this
    by_cases hp : (p0' : ℕ) = 0
    · have : p0' = ⟨0, hr0⟩ := by simpa [Fin.ext_iff] using hp
      rw [this, ← hz, hz0]
    · rw [hother p0' hp, hz0, mul_zero]
  -- types
  set a : Fin 4 → ℝ := fun t => ∑ s, Vt s t * y (Sum.inl (s, i0 k hk)) with ha
  have hrows : ∀ (t : Fin 4) (n : Fin k), (Sum.inl (t, n) : Ag k r) ≠ ref k r hk →
      a t + (if n = i0 k hk then -∑ m, (if m = i0 k hk then 0 else y (Sum.inl (t, m)))
        else y (Sum.inl (t, n))) = 0 := by
    intro t n hn
    have h := hrow _ hn
    rw [Fintype.sum_sum_type] at h
    have h2 : ∑ p : Fin r, vv k r hk (Sum.inr p) (Sum.inl (t, n)) * y (Sum.inr p) = 0 :=
      Finset.sum_eq_zero (fun p _ => by rw [hpass, mul_zero])
    rw [h2, add_zero, Fintype.sum_prod_type] at h
    refine Eq.trans ?_ h
    have e : ∀ (s : Fin 4) (m : Fin k),
        vv k r hk (Sum.inl (s, m)) (Sum.inl (t, n)) * y (Sum.inl (s, m))
        = (if m = i0 k hk then Vt s t * y (Sum.inl (s, m)) else 0)
          + (if s = t then (if m = i0 k hk then 0 else
              (if n = m then y (Sum.inl (t, m)) else 0)
              - (if n = i0 k hk then y (Sum.inl (t, m)) else 0)) else 0) := by
      intro s m
      by_cases hm : m = i0 k hk
      · simp [vv, hm]
      · by_cases hst : s = t
        · subst hst
          simp [vv, hm, Pi.single_apply, sub_mul, ite_mul]
        · have hts : t ≠ s := Ne.symm hst
          simp [vv, hm, hst, hts]
    have h3 : ∀ F : Fin k → ℝ, ∑ s : Fin 4, ∑ m, (if s = t then F m else 0) = ∑ m, F m := by
      intro F
      rw [Finset.sum_comm]; simp
    have h4 : ∑ s : Fin 4, ∑ m : Fin k, (if m = i0 k hk then Vt s t * y (Sum.inl (s, m)) else 0)
        = a t := by
      simp [ha]
    rw [Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun m _ => e s m))]
    simp only [Finset.sum_add_distrib]
    rw [h3, h4]
    congr 1
    by_cases hn0 : n = i0 k hk
    · rw [ite_eq_left hn0, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      by_cases hm : m = i0 k hk
      · rw [ite_eq_left hm, ite_eq_left hm]; simp
      · have h5 : n ≠ m := by rw [hn0]; exact Ne.symm hm
        rw [ite_eq_right hm, ite_eq_right hm, ite_eq_right h5, ite_eq_left hn0, zero_sub]
    · rw [ite_eq_right hn0]
      rw [Finset.sum_eq_single n (fun m _ hm => by
        have : n ≠ m := Ne.symm hm
        simp [this, hn0]) (by simp)]
      simp [hn0]
  have hcl : ∀ (t : Fin 4) (n : Fin k), n ≠ i0 k hk → y (Sum.inl (t, n)) = -a t := by
    intro t n hn
    have h := hrows t n (by
      simp only [ref, ne_eq, Sum.inl.injEq, Prod.mk.injEq, not_and]
      intro _; exact hn)
    rw [ite_eq_right hn] at h
    linarith
  have hat : ∀ t : Fin 4, t ≠ 0 → a t = 0 := by
    intro t ht
    have h := hrows t (i0 k hk) (by simp [ref, ht])
    rw [ite_eq_left rfl] at h
    have e : ∀ m : Fin k, (if m = i0 k hk then (0 : ℝ) else y (Sum.inl (t, m)))
        = -a t - (if m = i0 k hk then -a t else 0) := by
      intro m
      by_cases hm : m = i0 k hk
      · simp [hm]
      · simp [hm, hcl t m hm]
    simp only [e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    have : (k : ℝ) * a t = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by linarith)
  have h1 := hat 1 (by decide)
  have h2 := hat 2 (by decide)
  have h3 := hat 3 (by decide)
  simp only [ha, Fin.sum_univ_four] at h1 h2 h3
  simp [Vt] at h1 h2 h3
  have y1 : y (Sum.inl (1, i0 k hk)) = 0 := by linarith
  have y2 : y (Sum.inl (2, i0 k hk)) = 0 := by linarith
  have y3 : y (Sum.inl (3, i0 k hk)) = 0 := by linarith
  have ys : ∀ s : Fin 4, y (Sum.inl (s, i0 k hk)) = 0 := by
    intro s
    fin_cases s
    · exact hyref
    · exact y1
    · exact y2
    · exact y3
  have a0 : ∀ t, a t = 0 := fun t => by simp [ha, ys]
  rintro (⟨t, n⟩ | p)
  · by_cases hn : n = i0 k hk
    · rw [hn]; exact ys t
    · rw [hcl t n hn, a0, neg_zero]
  · exact hpass p

/-- The restricted Jacobian at `ε = 0` has negative determinant. -/
lemma det0 (hr : r ≤ 3) :
    (JrFun (fun _ => dd k r) qq (CC k r 0) (ref k r hk)).det < 0 := by
  set V : Matrix {i // i ≠ ref k r hk} {i // i ≠ ref k r hk} ℝ :=
    Matrix.of (fun i j => vv k r hk j.1 i.1) with hV
  have hmul : JrFun (fun _ => dd k r) qq (CC k r 0) (ref k r hk) * V =
      V * Matrix.diagonal (fun j => ev k r hk j.1) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    have h1 : ∑ c : {c // c ≠ ref k r hk},
          (JJ k r i.1 c.1 - JJ k r i.1 (ref k r hk)) * vv k r hk j.1 c.1
        = ∑ c, (JJ k r i.1 c - JJ k r i.1 (ref k r hk)) * vv k r hk j.1 c := by
      rw [← Finset.sum_subtype (Finset.univ.erase (ref k r hk)) (p := fun c => c ≠ ref k r hk)
        (by simp) (fun c => (JJ k r i.1 c - JJ k r i.1 (ref k r hk)) * vv k r hk j.1 c)]
      exact Finset.sum_erase _ (by simp)
    have h2 : ∑ c, (JJ k r i.1 c - JJ k r i.1 (ref k r hk)) * vv k r hk j.1 c
        = ∑ c, JJ k r i.1 c * vv k r hk j.1 c := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, vv_sum, mul_zero, sub_zero]
    show ∑ c : {c // c ≠ ref k r hk},
          (JJ k r i.1 c.1 - JJ k r i.1 (ref k r hk)) * vv k r hk j.1 c.1
        = vv k r hk j.1 i.1 * ev k r hk j.1
    rw [h1, h2, Jv k r hk j.1 i.1 j.2, mul_comm]
  have hVdet : V.det ≠ 0 := by
    intro h0
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hx0
    set y : Ag k r → ℝ := fun j => if h : j ≠ ref k r hk then x ⟨j, h⟩ else 0 with hy
    have hyref : y (ref k r hk) = 0 := by simp [hy]
    have hrow : ∀ i, i ≠ ref k r hk → ∑ j, vv k r hk j i * y j = 0 := by
      intro i hi
      have h := congrFun hx ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
      rw [← h]
      have h1 : ∑ j : {j // j ≠ ref k r hk}, vv k r hk j.1 i * y j.1
          = ∑ j, vv k r hk j i * y j := by
        rw [← Finset.sum_subtype (Finset.univ.erase (ref k r hk)) (p := fun c => c ≠ ref k r hk)
          (by simp) (fun j => vv k r hk j i * y j)]
        exact Finset.sum_erase _ (by simp [hyref])
      rw [← h1]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [hV, hy, j.2]
    funext j
    have : y j.1 = x j := by simp [hy, j.2]
    rw [← this, Pi.zero_apply]
    exact indep k r hk y hyref hrow j.1
  have hdet : (JrFun (fun _ => dd k r) qq (CC k r 0) (ref k r hk)).det
      = ∏ j : {i // i ≠ ref k r hk}, ev k r hk j.1 := by
    have h := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm V.det] at h
    exact mul_right_cancel₀ hVdet h
  rw [hdet]
  have h1 : (Sum.inl (1, i0 k hk) : Ag k r) ≠ ref k r hk := by simp [ref]
  rw [← Finset.mul_prod_erase Finset.univ (fun j : {i // i ≠ ref k r hk} => ev k r hk j.1)
    (Finset.mem_univ ⟨_, h1⟩)]
  have hneg : ev k r hk (Sum.inl (1, i0 k hk)) < 0 := by
    simp only [ev, Sum.elim_inl, ite_true]
    exact l1_neg k r hk hr
  refine mul_neg_of_neg_of_pos hneg (Finset.prod_pos (fun j hj => ?_))
  have hj1 : j.1 ≠ Sum.inl (1, i0 k hk) := by
    intro h
    exact (Finset.mem_erase.mp hj).1 (Subtype.ext h)
  obtain ⟨j, hjr⟩ := j
  have hT := TT_pos k r hk
  have hb := b0_pos k r hk
  have hS := SS_pos k r hk
  rcases j with ⟨s, m⟩ | p
  · simp only [ev, Sum.elim_inl]
    split_ifs with hm
    · subst hm
      fin_cases s
      · exact absurd rfl hjr
      · exact absurd rfl hj1
      · exact l2_pos k r hk
      · exact l2_pos k r hk
    · positivity
  · simp only [ev, Sum.elim_inr]
    split_ifs
    · unfold sig; positivity
    · exact hb

end Vectors

/-! ### Moving to `ε > 0` -/
lemma cont_U (i : Ag k r) (w : Fin 4) : Continuous (fun ε => U k r ε i w) := by
  rcases i with ⟨t, j⟩ | p
  · fin_cases t <;> fin_cases w <;> simp [U, ty, PP] <;> fun_prop
  · simp [U]; fun_prop

lemma cont_bb (i : Ag k r) (w : Fin 4) (hk : 2 ≤ k) :
    ContinuousAt (fun ε => bb k r ε i w) 0 := by
  have h0 := U_nonneg0 k r hk i w
  have hne : U k r 0 i w + dd k r ≠ 0 := by
    have := dd_pos k r hk
    positivity
  exact (cont_U k r i w).continuousAt.div ((cont_U k r i w).continuousAt.add continuousAt_const) hne

lemma cont_det (hk : 2 ≤ k) : ContinuousAt
    (fun ε => (JrFun (fun _ => dd k r) qq (CC k r ε) (ref k r hk)).det) 0 := by
  have hS : ∀ w, ContinuousAt (fun ε => SFun (fun _ => dd k r) (CC k r ε) w) 0 := by
    intro w
    simp only [SFun, bFun_eq k r hk]
    exact tendsto_finsetSum _ (fun i _ => continuousAt_const.mul (cont_bb k r i w hk))
  have hC : ∀ i w, ContinuousAt (fun ε => CC k r ε i w) 0 := fun i w =>
    ((cont_U k r i w).continuousAt).sub continuousAt_const
  have h1 : ∀ i, ContinuousAt (fun ε => ∑ w, qq w * bb k r ε i w) 0 := by
    intro i
    have ht : ∀ w, ContinuousAt (fun ε => qq w * bb k r ε i w) 0 :=
      fun w => continuousAt_const.mul (cont_bb k r i w hk)
    exact tendsto_finsetSum Finset.univ (fun w _ => ht w)
  have h2 : ∀ i j, ContinuousAt (fun ε => ∑ w, qq w * (CC k r ε i w - dd k r * bb k r ε i w) *
      bb k r ε j w / SFun (fun _ => dd k r) (CC k r ε) w) 0 := by
    intro i j
    have ht : ∀ w, ContinuousAt (fun ε => qq w * (CC k r ε i w - dd k r * bb k r ε i w) *
        bb k r ε j w / SFun (fun _ => dd k r) (CC k r ε) w) 0 := fun w =>
      ((continuousAt_const.mul ((hC i w).sub (continuousAt_const.mul (cont_bb k r i w hk)))).mul
        (cont_bb k r j w hk)).div (hS w) (by rw [S_eq k r hk]; exact (SS_pos k r hk).ne')
    exact tendsto_finsetSum Finset.univ (fun w _ => ht w)
  have hJ : ∀ i j, ContinuousAt (fun ε => JFun (fun _ => dd k r) qq (CC k r ε) i j) 0 := by
    intro i j
    have h : (fun ε => JFun (fun _ => dd k r) qq (CC k r ε) i j)
        = fun ε => (if i = j then (1 : ℝ) else 0) * (∑ w, qq w * bb k r ε i w)
          + ∑ w, qq w * (CC k r ε i w - dd k r * bb k r ε i w) *
              bb k r ε j w / SFun (fun _ => dd k r) (CC k r ε) w := by
      funext ε
      unfold JFun
      simp only [bFun_eq k r hk]
      by_cases h : i = j <;> simp [h]
    rw [h]
    exact (continuousAt_const.mul (h1 i)).add (h2 i j)
  have hM : ContinuousAt (fun ε => JrFun (fun _ => dd k r) qq (CC k r ε) (ref k r hk)) 0 :=
    continuousAt_pi.mpr (fun i => continuousAt_pi.mpr (fun j => (hJ _ _).sub (hJ _ _)))
  exact (continuous_id.matrix_det.continuousAt).comp hM

/-- **The witness** with `4 k + r` equal agents and four states. -/
theorem witness_four_states (hk : 2 ≤ k) (hr : r ≤ 3) :
    ∃ W : NegJacWitness (Ag k r) (Fin 4), ∀ i, W.δ i = 1 / (4 * (k : ℝ) + r) := by
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (JrFun (fun _ => dd k r) qq (CC k r ε) (ref k r hk)).det < 0 ∧ 0 < ε ∧ ε < 1 / 2 := by
    have h1 : ∀ᶠ ε in nhds (0 : ℝ),
        (JrFun (fun _ => dd k r) qq (CC k r ε) (ref k r hk)).det < 0 :=
      (cont_det k r hk).eventually (Iio_mem_nhds (det0 k r hk hr))
    have h2 : ∀ᶠ ε in nhds (0 : ℝ), ε < 1 / 2 := Iio_mem_nhds (by norm_num)
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin]
      with ε a b c
    exact ⟨a, c, b⟩
  obtain ⟨ε, hdet, h0, h1⟩ := hev.exists
  have hU := U_pos k r hk h0 h1
  have hfeas : ∀ i w, 0 < CC k r ε i w + deltaNeg (fun _ => dd k r) i := fun i w => by
    rw [feas_iff k r hk]; exact hU i w
  have hS : ∀ w, 0 < SFun (fun _ => dd k r) (CC k r ε) w :=
    fun w => by
      have : Nonempty (Ag k r) := ⟨ref k r hk⟩
      exact SFun_pos (fun _ => dd_pos k r hk) hfeas w
  refine ⟨{ δ := fun _ => dd k r, q := qq, C := CC k r ε, ref := ref k r hk,
            δ_pos := fun _ => dd_pos k r hk, q_pos := fun w => by unfold qq; norm_num,
            q_sum := by simp [qq], feas := hfeas,
            market_clearing := market k r hk ε, zero_mean := zmean k r ε, S_pos := hS,
            col_sum := fun j =>
              JFun_col_sum_eq_zero _ _ _ (market k r hk ε) (fun w => (hS w).ne') j,
            det_neg := hdet }, fun _ => rfl⟩

end Family

/-! ## Headline theorem -/

/-- **Equal risk tolerances, all `n ≥ 5`.** For `n ≥ 7` with at least four states, and for
`n ≥ 5` with at least five states, there is a strictly interior equilibrium with `δ_i = 1/n` and
`det J_r < 0` (the fields of `NegJacWitness`), realised by beliefs `(Q*, C*)`. -/
theorem equal_tolerance_negative_det_all (n m : ℕ)
    (h : (7 ≤ n ∧ 4 ≤ m) ∨ (5 ≤ n ∧ 5 ≤ m)) :
    ∃ W : NegJacWitness (Fin n) (Fin m), (∀ i, W.δ i = 1 / (n : ℝ)) ∧
      ∃ (Qs : Fin m → ℝ) (Cs : Fin n → Fin m → ℝ) (z : Fin n → ℝ),
        IsEquilibrium W.δ Qs Cs z W.C W.q := by
  have big : 8 ≤ n → 4 ≤ m → ∃ W : NegJacWitness (Fin n) (Fin m), (∀ i, W.δ i = 1 / (n : ℝ)) ∧
      ∃ (Qs : Fin m → ℝ) (Cs : Fin n → Fin m → ℝ) (z : Fin n → ℝ),
        IsEquilibrium W.δ Qs Cs z W.C W.q := by
    intro hn hm
    obtain ⟨k, r, hk, hr, rfl⟩ : ∃ k r, 2 ≤ k ∧ r ≤ 3 ∧ n = 4 * k + r :=
      ⟨n / 4, n % 4, by omega, by omega, by omega⟩
    obtain ⟨W, hW⟩ := witness_four_states k r hk hr
    let e : Ag k r ≃ Fin (4 * k + r) :=
      (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin r))).trans finSumFinEquiv
    let W1 := (transportWitness W e (Equiv.refl (Fin 4))).1
    have : NeZero (4 * k + r) := ⟨by omega⟩
    refine finish W1 0 hm _ (fun i => ?_)
    show W.δ _ = _
    rw [hW]
    push_cast
    ring
  by_cases h8 : 8 ≤ n
  · exact big h8 (by omega)
  have hn : n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases hn with rfl | rfl | rfl
  · exact finish witnessE55 0 (by omega) _ (fun i => by
      show ((δE55 i : ℚ) : ℝ) = _
      rw [δE55_eq]; norm_num)
  · exact finish witnessE6 0 (by omega) _ (fun i => by
      show ((δE6 i : ℚ) : ℝ) = _
      rw [δE6_eq]; norm_num)
  · exact finish witnessE7 0 (by omega) _ (fun i => by
      show ((δE7 i : ℚ) : ℝ) = _
      rw [δE7_eq]; norm_num)

/-- Non-vacuity: a concrete case, twenty-three agents and four states. -/
example : ∃ W : NegJacWitness (Fin 23) (Fin 4), ∀ i, W.δ i = 1 / 23 := by
  obtain ⟨W, h, _⟩ := equal_tolerance_negative_det_all 23 4 (Or.inl ⟨by omega, le_rfl⟩)
  exact ⟨W, fun i => by rw [h]; norm_num⟩

end AKEqualAll

#print axioms AKEqualAll.equal_tolerance_negative_det_all
