import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
  Main_suff.lean
  Companion Lean 4.36 + Mathlib formalization for
  Lukkarinen & Pakkanen (2016), Open Question 2.14:

  Part 1 — Exact Sufficiency Theorem (`TV(S) < ∞ ⇒ No Arbitrage`):
    If `S : ℝ → ℝ` is continuous on `[0, T]`, bounded below by `m > 0`, and has
    finite total variation `eVariationOn S (Set.Icc 0 T) < ⊤` (equivalently `≠ ⊤`),
    then for any admissible self-financing strategy `(φ, ψ, V)` with
    `0 ≤ φ`, `0 ≤ ψ`, `V t = φ t * S t + ψ t`, continuous `V`, `V 0 = 0`, and
    `HasRiemannStieltjesIntegral φ S 0 t (V t)` on `[0, T]`, Grönwall's inequality
    forces `V t = 0` (and hence `φ t = 0`, `ψ t = 0`) for all `t ∈ [0, T]`.
    We also prove the discrete exponential Grönwall bound and zero-seed corollary.

  Part 2 — Sharp Phase-Transition Theorem over `ℝ` (`r_k = c / k`):
    For `c > 0`, define the exact backward cash sequence `C_phase c 1 = 1`,
    `C_phase c (k + 1) = C_phase c k / (1 + c / k)`, and share holding
    `a_phase c k = C_phase c (k + 1)` with cycle total variation `2 * a_phase c (k + 1)`.
    We prove:
      * Exact telescoping profit `∑_{k=0}^{N-1} a_phase c (k+1) * (c / (k+1)) = 1 - C_phase c (N+1)`,
      * Vanishing seed `C_phase c (N + 1) → 0` for every `c > 0`,
      * `1 < c → Summable (fun k => 2 * a_phase c (k + 1))` (convergent `TV(φ)`),
      * `0 < c → c ≤ 1 → ¬ Summable (fun k => 2 * a_phase c (k + 1))` (divergent `TV(φ)`),
      * Sharp equivalence `phase_transition_iff : 0 < c → (Summable (fun k => 2 * a_phase c (k + 1)) ↔ 1 < c)`.
-/

namespace LukkarinenPakkanen2016Suff

open BigOperators Finset Filter Topology

/-! ## Part 1: Exact Sufficiency Theorem (`TV(S) < ∞ ⇒ No Arbitrage`) -/

/-- A tagged partition of `[a, b]` (matching `Main.lean`). -/
structure TaggedPartition (a b : ℝ) where
  n : ℕ
  pts : Fin (n + 1) → ℝ
  tag : Fin n → ℝ
  pts_zero : pts 0 = a
  pts_last : pts ⟨n, Nat.lt_succ_self n⟩ = b
  mono : Monotone pts
  tag_mem : ∀ i : Fin n, tag i ∈ Set.Icc (pts i.castSucc) (pts i.succ)

/-- Mesh size of a tagged partition (matching `Main.lean`). -/
noncomputable def TaggedPartition.mesh {a b : ℝ} (P : TaggedPartition a b) : ℝ :=
  if h : 0 < P.n then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun (i : Fin P.n) => P.pts i.succ - P.pts i.castSucc)
  else 0

/-- Riemann–Stieltjes sum `∑_{i=0}^{n-1} f(ξ_i) (g(x_{i+1}) - g(x_i))` (matching `Main.lean`). -/
noncomputable def rsSum {a b : ℝ} (f g : ℝ → ℝ) (P : TaggedPartition a b) : ℝ :=
  ∑ i : Fin P.n, f (P.tag i) * (g (P.pts i.succ) - g (P.pts i.castSucc))

/-- Proper Riemann–Stieltjes integral definition (matching `Main.lean`). -/
def HasRiemannStieltjesIntegral (f g : ℝ → ℝ) (a b I : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ P : TaggedPartition a b, P.mesh < δ → |rsSum f g P - I| < ε

/-- Helper: concatenate a tagged partition of `[a, b]` with one of `[b, c]`. -/
def TaggedPartition.concat {a b c : ℝ} (P₁ : TaggedPartition a b) (P₂ : TaggedPartition b c) :
    TaggedPartition a c where
  n := P₁.n + P₂.n
  pts i :=
    if h : i.val ≤ P₁.n then P₁.pts ⟨i.val, by omega⟩
    else P₂.pts ⟨i.val - P₁.n, by omega⟩
  tag i :=
    if h : i.val < P₁.n then P₁.tag ⟨i.val, h⟩
    else P₂.tag ⟨i.val - P₁.n, by omega⟩
  pts_zero := by simp [P₁.pts_zero]
  pts_last := by
    by_cases h : P₂.n = 0
    · have hle : P₁.n + P₂.n ≤ P₁.n := by omega
      simp only [hle, dite_true]
      have hbc : b = c := by
        calc b = P₂.pts 0 := P₂.pts_zero.symm
          _ = P₂.pts ⟨P₂.n, Nat.lt_succ_self _⟩ := by congr; ext; simp [h]
          _ = c := P₂.pts_last
      have heq : (⟨P₁.n + P₂.n, by omega⟩ : Fin (P₁.n + 1)) = ⟨P₁.n, Nat.lt_succ_self _⟩ := by
        ext; simp [h]
      rw [heq, P₁.pts_last, hbc]
    · have hgt : ¬ (P₁.n + P₂.n ≤ P₁.n) := by omega
      simp only [hgt, dite_false]
      have heq : (⟨P₁.n + P₂.n - P₁.n, by omega⟩ : Fin (P₂.n + 1)) = ⟨P₂.n, Nat.lt_succ_self _⟩ := by
        ext; simp
      rw [heq, P₂.pts_last]
  mono := by
    intro i j hij
    have hi : i.val ≤ j.val := hij
    dsimp only
    split_ifs with h1 h2 h3
    · exact P₁.mono (show (⟨i.val, by omega⟩ : Fin (P₁.n + 1)) ≤ ⟨j.val, by omega⟩ by exact hi)
    · have hle1 : P₁.pts ⟨i.val, by omega⟩ ≤ b := by
        have h' := P₁.mono (show (⟨i.val, by omega⟩ : Fin (P₁.n + 1)) ≤ ⟨P₁.n, Nat.lt_succ_self _⟩ by exact h1)
        exact h'.trans_eq P₁.pts_last
      have hle2 : b ≤ P₂.pts ⟨j.val - P₁.n, by omega⟩ := by
        have h' := P₂.mono (show (0 : Fin (P₂.n + 1)) ≤ ⟨j.val - P₁.n, by omega⟩ from Nat.zero_le _)
        exact P₂.pts_zero.symm.trans_le h'
      exact hle1.trans hle2
    · omega
    · exact P₂.mono (show (⟨i.val - P₁.n, by omega⟩ : Fin (P₂.n + 1)) ≤ ⟨j.val - P₁.n, by omega⟩ by
        change i.val - P₁.n ≤ j.val - P₁.n; omega)
  tag_mem := by
    intro i
    change
      (if h : i.val < P₁.n then P₁.tag ⟨i.val, h⟩ else P₂.tag ⟨i.val - P₁.n, by omega⟩) ∈
        Set.Icc
          (if h : i.val ≤ P₁.n then P₁.pts ⟨i.val, by omega⟩ else P₂.pts ⟨i.val - P₁.n, by omega⟩)
          (if h : i.val + 1 ≤ P₁.n then P₁.pts ⟨i.val + 1, by omega⟩ else P₂.pts ⟨i.val + 1 - P₁.n, by omega⟩)
    by_cases h : i.val < P₁.n
    · have h1 : i.val ≤ P₁.n := by omega
      have h2 : i.val + 1 ≤ P₁.n := by omega
      simp only [h, h1, h2, dite_true]
      exact P₁.tag_mem ⟨i.val, h⟩
    · have h2 : ¬ (i.val + 1 ≤ P₁.n) := by omega
      simp only [h, h2, dite_false]
      by_cases hEq : i.val = P₁.n
      · have hle : i.val ≤ P₁.n := by omega
        simp only [hle, dite_true]
        have hP1 : P₁.pts ⟨i.val, by omega⟩ = b := by
          have : (⟨i.val, by omega⟩ : Fin (P₁.n + 1)) = ⟨P₁.n, Nat.lt_succ_self _⟩ := by ext; simp [hEq]
          rw [this, P₁.pts_last]
        have hP2 : P₂.pts ⟨i.val - P₁.n, by omega⟩ = b := by
          have : (⟨i.val - P₁.n, by omega⟩ : Fin (P₂.n + 1)) = 0 := by ext; simp [hEq]
          rw [this, P₂.pts_zero]
        have hmem := P₂.tag_mem ⟨i.val - P₁.n, by omega⟩
        rw [hP1]
        have hP2_eq : P₂.pts (⟨i.val - P₁.n, by omega⟩ : Fin P₂.n).castSucc = b := by
          have : (⟨i.val - P₁.n, by omega⟩ : Fin P₂.n).castSucc = 0 := by ext; simp [hEq]
          rw [this, P₂.pts_zero]
        have hP2_succ : P₂.pts (⟨i.val - P₁.n, by omega⟩ : Fin P₂.n).succ =
            P₂.pts ⟨i.val + 1 - P₁.n, by omega⟩ := by
          congr 1; ext; change i.val - P₁.n + 1 = i.val + 1 - P₁.n; omega
        rw [hP2_eq, hP2_succ] at hmem
        exact hmem
      · have hlt : ¬ (i.val ≤ P₁.n) := by omega
        simp only [hlt, dite_false]
        have hmem := P₂.tag_mem ⟨i.val - P₁.n, by omega⟩
        have hP2_succ : P₂.pts (⟨i.val - P₁.n, by omega⟩ : Fin P₂.n).succ =
            P₂.pts ⟨i.val + 1 - P₁.n, by omega⟩ := by
          congr 1; ext; change i.val - P₁.n + 1 = i.val + 1 - P₁.n; omega
        rw [hP2_succ] at hmem
        exact hmem

lemma TaggedPartition.mesh_nonneg {a b : ℝ} (P : TaggedPartition a b) : 0 ≤ P.mesh := by
  unfold TaggedPartition.mesh
  split_ifs with h
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
      (fun (i : Fin P.n) => P.pts i.succ - P.pts i.castSucc)
    have hsub : 0 ≤ P.pts i.succ - P.pts i.castSucc :=
      sub_nonneg.mpr (P.mono (Fin.castSucc_le_succ i))
    exact hsub.trans (Finset.le_sup' (fun (j : Fin P.n) => P.pts j.succ - P.pts j.castSucc)
      (Finset.mem_univ i))
  · exact le_rfl

lemma TaggedPartition.mesh_concat_lt {a b c δ : ℝ} (P₁ : TaggedPartition a b) (P₂ : TaggedPartition b c)
    (hδ : 0 < δ) (h₁ : P₁.mesh < δ) (h₂ : P₂.mesh < δ) :
    (P₁.concat P₂).mesh < δ := by
  unfold TaggedPartition.mesh
  split_ifs with h
  · refine (Finset.sup'_lt_iff _).mpr fun i _ => ?_
    have hi_lt : i.val < P₁.n + P₂.n := i.isLt
    change
      (if h' : i.val + 1 ≤ P₁.n then P₁.pts ⟨i.val + 1, by omega⟩ else P₂.pts ⟨i.val + 1 - P₁.n, by omega⟩) -
      (if h' : i.val ≤ P₁.n then P₁.pts ⟨i.val, by omega⟩ else P₂.pts ⟨i.val - P₁.n, by omega⟩) < δ
    by_cases hi : i.val < P₁.n
    · have hle1 : i.val ≤ P₁.n := by omega
      have hle2 : i.val + 1 ≤ P₁.n := by omega
      simp only [hle1, hle2, dite_true]
      have hpos : 0 < P₁.n := by omega
      have hle := Finset.le_sup' (f := fun (j : Fin P₁.n) => P₁.pts j.succ - P₁.pts j.castSucc)
        (Finset.mem_univ ⟨i.val, hi⟩)
      unfold TaggedPartition.mesh at h₁
      simp only [hpos, dite_true] at h₁
      exact hle.trans_lt h₁
    · have hpos2 : 0 < P₂.n := by omega
      have hgt2 : ¬ (i.val + 1 ≤ P₁.n) := by omega
      simp only [hgt2, dite_false]
      have hstep : P₂.pts ⟨i.val + 1 - P₁.n, by omega⟩ -
          (if h' : i.val ≤ P₁.n then P₁.pts ⟨i.val, by omega⟩ else P₂.pts ⟨i.val - P₁.n, by omega⟩) =
          P₂.pts (⟨i.val - P₁.n, by omega⟩ : Fin P₂.n).succ -
          P₂.pts (⟨i.val - P₁.n, by omega⟩ : Fin P₂.n).castSucc := by
        split_ifs with h'
        · have heq : i.val = P₁.n := by omega
          have hP1 : P₁.pts ⟨i.val, by omega⟩ = b := by
            have : (⟨i.val, by omega⟩ : Fin (P₁.n + 1)) = ⟨P₁.n, Nat.lt_succ_self _⟩ := by ext; simp [heq]
            rw [this, P₁.pts_last]
          have hP2 : P₂.pts (⟨i.val - P₁.n, by omega⟩ : Fin P₂.n).castSucc = b := by
            have : (⟨i.val - P₁.n, by omega⟩ : Fin P₂.n).castSucc = 0 := by ext; simp [heq]
            rw [this, P₂.pts_zero]
          rw [hP1, hP2]
          congr 2; ext; change i.val + 1 - P₁.n = i.val - P₁.n + 1; omega
        · congr 2; ext; change i.val + 1 - P₁.n = i.val - P₁.n + 1; omega
      rw [hstep]
      have hle := Finset.le_sup' (f := fun (j : Fin P₂.n) => P₂.pts j.succ - P₂.pts j.castSucc)
        (Finset.mem_univ ⟨i.val - P₁.n, by omega⟩)
      unfold TaggedPartition.mesh at h₂
      simp only [hpos2, dite_true] at h₂
      exact hle.trans_lt h₂
  · exact hδ

lemma rsSum_concat {a b c : ℝ} (f g : ℝ → ℝ) (P₁ : TaggedPartition a b) (P₂ : TaggedPartition b c) :
    rsSum f g (P₁.concat P₂) = rsSum f g P₁ + rsSum f g P₂ := by
  unfold rsSum
  let F : Fin (P₁.n + P₂.n) → ℝ := fun i =>
    f (if h : i.val < P₁.n then P₁.tag ⟨i.val, h⟩ else P₂.tag ⟨i.val - P₁.n, by omega⟩) *
    (g (if h : i.val + 1 ≤ P₁.n then P₁.pts ⟨i.val + 1, by omega⟩ else P₂.pts ⟨i.val + 1 - P₁.n, by omega⟩) -
     g (if h : i.val ≤ P₁.n then P₁.pts ⟨i.val, by omega⟩ else P₂.pts ⟨i.val - P₁.n, by omega⟩))
  change ∑ i : Fin (P₁.n + P₂.n), F i = _
  rw [Fin.sum_univ_add (a := P₁.n) (b := P₂.n) F]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [F]
    have h1 : i.val < P₁.n := i.isLt
    have h2 : i.val ≤ P₁.n := by omega
    have h3 : i.val + 1 ≤ P₁.n := by omega
    simp only [Fin.val_castAdd, h1, h2, h3, dite_true]
    rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [F]
    have h1 : ¬ (P₁.n + i.val < P₁.n) := by omega
    have h3 : ¬ (P₁.n + i.val + 1 ≤ P₁.n) := by omega
    simp only [Fin.val_natAdd, h1, h3, dite_false]
    have htag : P₂.tag ⟨P₁.n + i.val - P₁.n, by omega⟩ = P₂.tag i := by
      congr 1; ext; simp
    have hsucc : P₂.pts ⟨P₁.n + i.val + 1 - P₁.n, by omega⟩ = P₂.pts i.succ := by
      congr 1; ext; change P₁.n + i.val + 1 - P₁.n = i.val + 1; omega
    by_cases h0 : i.val = 0
    · have hle : P₁.n + i.val ≤ P₁.n := by omega
      simp only [hle, dite_true]
      have hP1 : P₁.pts ⟨P₁.n + i.val, by omega⟩ = b := by
        have : (⟨P₁.n + i.val, by omega⟩ : Fin (P₁.n + 1)) = ⟨P₁.n, Nat.lt_succ_self _⟩ := by
          ext; simp [h0]
        rw [this, P₁.pts_last]
      have hP2 : P₂.pts i.castSucc = b := by
        have : i.castSucc = 0 := by ext; simp [h0]
        rw [this, P₂.pts_zero]
      rw [htag, hsucc, hP1, hP2]
    · have hgt : ¬ (P₁.n + i.val ≤ P₁.n) := by omega
      simp only [hgt, dite_false]
      have hcast : P₂.pts ⟨P₁.n + i.val - P₁.n, by omega⟩ = P₂.pts i.castSucc := by
        congr 1; ext; simp
      rw [htag, hsucc, hcast]

/-- Existence of a uniform tagged partition of `[a, b]` with mesh `< δ` for any `a ≤ b` and `δ > 0`. -/
lemma exists_taggedPartition_mesh_lt {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) :
    ∃ P : TaggedPartition a b, P.mesh < δ := by
  by_cases heq : a = b
  · subst heq
    refine ⟨{
      n := 0
      pts := fun _ => a
      tag := fun i => Fin.elim0 i
      pts_zero := rfl
      pts_last := rfl
      mono := fun _ _ _ => le_rfl
      tag_mem := fun i => Fin.elim0 i
    }, ?_⟩
    simp [TaggedPartition.mesh, hδ]
  · obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
    have hpos : 0 < N := by
      have : 0 < (b - a) / δ := div_pos (sub_pos.mpr (lt_of_le_of_ne hab heq)) hδ
      exact_mod_cast this.trans hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hpos
    have hstep_lt : (b - a) / (N : ℝ) < δ := by
      rw [div_lt_iff₀ hNpos]
      have := (div_lt_iff₀ hδ).mp hN
      linarith
    refine ⟨{
      n := N
      pts := fun i => a + (i.val : ℝ) * ((b - a) / (N : ℝ))
      tag := fun i => a + (i.val : ℝ) * ((b - a) / (N : ℝ))
      pts_zero := by simp
      pts_last := by
        field_simp [hNpos.ne']
        ring
      mono := by
        intro i j hij
        have hle : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hij
        have hstep_nonneg : 0 ≤ (b - a) / (N : ℝ) := div_nonneg (sub_nonneg.mpr hab) hNpos.le
        nlinarith
      tag_mem := by
        intro i
        have hstep_nonneg : 0 ≤ (b - a) / (N : ℝ) := div_nonneg (sub_nonneg.mpr hab) hNpos.le
        refine ⟨le_rfl, ?_⟩
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
        linarith
    }, ?_⟩
    unfold TaggedPartition.mesh
    simp only [hpos, dite_true]
    refine (Finset.sup'_lt_iff _).mpr fun i _ => ?_
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    linarith

/-- Total variation function `A(t) = TV_{[0, t]}(S)` as a real number. -/
noncomputable def varFn (S : ℝ → ℝ) (t : ℝ) : ℝ :=
  (eVariationOn S (Set.Icc 0 t)).toReal

lemma varFn_zero (S : ℝ → ℝ) : varFn S 0 = 0 := by
  unfold varFn
  simp [Set.Icc_self, eVariationOn.subsingleton]

lemma varFn_nonneg (S : ℝ → ℝ) (t : ℝ) : 0 ≤ varFn S t :=
  ENNReal.toReal_nonneg

lemma varFn_mono {S : ℝ → ℝ} {T : ℝ} (hTV : eVariationOn S (Set.Icc 0 T) ≠ ⊤)
    {s t : ℝ} (hst : s ≤ t) (ht : t ≤ T) :
    varFn S s ≤ varFn S t := by
  unfold varFn
  have hsub1 : Set.Icc (0 : ℝ) s ⊆ Set.Icc 0 t := Set.Icc_subset_Icc_right hst
  have hsub2 : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht
  have hfin : eVariationOn S (Set.Icc 0 t) ≠ ⊤ :=
    ne_top_of_le_ne_top hTV (eVariationOn.mono S hsub2)
  exact ENNReal.toReal_mono hfin (eVariationOn.mono S hsub1)

lemma varFn_sub_eq {S : ℝ → ℝ} {T : ℝ} (hTV : eVariationOn S (Set.Icc 0 T) ≠ ⊤)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    varFn S t - varFn S s = (eVariationOn S (Set.Icc s t)).toReal := by
  unfold varFn
  have hadd : eVariationOn S (Set.Icc 0 s) + eVariationOn S (Set.Icc s t) =
      eVariationOn S (Set.Icc 0 t) := by
    have h := eVariationOn.Icc_add_Icc S (s := Set.Icc (0 : ℝ) T) hs hst ⟨hs, hst.trans ht⟩
    have h1 : Set.Icc (0 : ℝ) T ∩ Set.Icc 0 s = Set.Icc 0 s :=
      Set.inter_eq_right.mpr (Set.Icc_subset_Icc_right (hst.trans ht))
    have h2 : Set.Icc (0 : ℝ) T ∩ Set.Icc s t = Set.Icc s t :=
      Set.inter_eq_right.mpr (Set.Icc_subset_Icc hs ht)
    have h3 : Set.Icc (0 : ℝ) T ∩ Set.Icc 0 t = Set.Icc 0 t :=
      Set.inter_eq_right.mpr (Set.Icc_subset_Icc_right ht)
    rwa [h1, h2, h3] at h
  have hfin_t : eVariationOn S (Set.Icc 0 t) ≠ ⊤ :=
    ne_top_of_le_ne_top hTV (eVariationOn.mono S (Set.Icc_subset_Icc_right ht))
  have hfin_s : eVariationOn S (Set.Icc 0 s) ≠ ⊤ :=
    ne_top_of_le_ne_top hTV (eVariationOn.mono S (Set.Icc_subset_Icc_right (hst.trans ht)))
  have hfin_st : eVariationOn S (Set.Icc s t) ≠ ⊤ :=
    ne_top_of_le_ne_top hTV (eVariationOn.mono S (Set.Icc_subset_Icc hs ht))
  have htr : (eVariationOn S (Set.Icc 0 s)).toReal + (eVariationOn S (Set.Icc s t)).toReal =
      (eVariationOn S (Set.Icc 0 t)).toReal := by
    rw [← ENNReal.toReal_add hfin_s hfin_st, hadd]
  linarith

lemma abs_sub_le_varFn_sub {S : ℝ → ℝ} {T : ℝ} (hTV : eVariationOn S (Set.Icc 0 T) ≠ ⊤)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    |S t - S s| ≤ varFn S t - varFn S s := by
  rw [varFn_sub_eq hTV hs hst ht]
  have hfin : eVariationOn S (Set.Icc s t) ≠ ⊤ :=
    ne_top_of_le_ne_top hTV (eVariationOn.mono S (Set.Icc_subset_Icc hs ht))
  have hed : edist (S t) (S s) ≤ eVariationOn S (Set.Icc s t) :=
    eVariationOn.edist_le S ⟨hst, le_rfl⟩ ⟨le_rfl, hst⟩
  have htr := ENNReal.toReal_mono hfin hed
  simpa [edist_dist, Real.dist_eq] using htr

/-- Sum of `|S(x_{i+1}) - S(x_i)|` over a tagged partition of `[s, t]` is bounded by `varFn S t - varFn S s`. -/
lemma sum_abs_diff_le_varFn_sub {S : ℝ → ℝ} {T s t : ℝ}
    (hTV : eVariationOn S (Set.Icc 0 T) ≠ ⊤)
    (hs : 0 ≤ s) (ht : t ≤ T) (P : TaggedPartition s t) :
    (∑ i : Fin P.n, |S (P.pts i.succ) - S (P.pts i.castSucc)|) ≤ varFn S t - varFn S s := by
  have hterm : ∀ i : Fin P.n,
      |S (P.pts i.succ) - S (P.pts i.castSucc)| ≤
        varFn S (P.pts i.succ) - varFn S (P.pts i.castSucc) := fun i => by
    have hlo : 0 ≤ P.pts i.castSucc :=
      hs.trans (P.pts_zero.symm.trans_le (P.mono (Fin.zero_le _)))
    have hmid : P.pts i.castSucc ≤ P.pts i.succ := P.mono (Fin.castSucc_le_succ i)
    have hhi : P.pts i.succ ≤ T :=
      ((P.mono (Fin.le_last _)).trans_eq P.pts_last).trans ht
    exact abs_sub_le_varFn_sub hTV hlo hmid hhi
  calc
    ∑ i : Fin P.n, |S (P.pts i.succ) - S (P.pts i.castSucc)|
        ≤ ∑ i : Fin P.n, (varFn S (P.pts i.succ) - varFn S (P.pts i.castSucc)) :=
          Finset.sum_le_sum fun i _ => hterm i
    _ = varFn S (P.pts ⟨P.n, Nat.lt_succ_self _⟩) - varFn S (P.pts 0) := by
          have htelescope : ∀ (m : ℕ) (f : Fin (m + 1) → ℝ),
              ∑ i : Fin m, (f i.succ - f i.castSucc) = f ⟨m, Nat.lt_succ_self _⟩ - f 0 := by
            intro m
            induction m with
            | zero => intro f; simp
            | succ k ih =>
                intro f
                rw [Fin.sum_univ_castSucc]
                have hprev := ih (fun i => f i.castSucc)
                simp only [Fin.succ_castSucc] at hprev ⊢
                rw [hprev]
                change (f ⟨k, by omega⟩ - f 0) + (f ⟨k + 1, by omega⟩ - f ⟨k, by omega⟩) =
                  f ⟨k + 1, by omega⟩ - f 0
                ring
          exact htelescope P.n (fun i => varFn S (P.pts i))
    _ = varFn S t - varFn S s := by rw [P.pts_zero, P.pts_last]

/-- Step inequality for any Riemann–Stieltjes integral `V t = ∫_0^t φ dS`
    with `0 ≤ φ ≤ V / m`, `0 ≤ V`, and `TV(S) < ∞`. -/
lemma rs_step_bound {S φ V : ℝ → ℝ} {T m s t M : ℝ}
    (hTV : eVariationOn S (Set.Icc 0 T) ≠ ⊤)
    (hm : 0 < m)
    (hM_nonneg : 0 ≤ M)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hphi_nonneg : ∀ x ∈ Set.Icc 0 T, 0 ≤ φ x)
    (hphi_le : ∀ x ∈ Set.Icc 0 T, φ x ≤ V x / m)
    (hV_le : ∀ x ∈ Set.Icc s t, V x ≤ M)
    (hRS_s : HasRiemannStieltjesIntegral φ S 0 s (V s))
    (hRS_t : HasRiemannStieltjesIntegral φ S 0 t (V t)) :
    V t - V s ≤ (M / m) * (varFn S t - varFn S s) := by
  by_contra hcontra
  push Not at hcontra
  set ε := (V t - V s - (M / m) * (varFn S t - varFn S s)) / 2 with hε_def
  have hε : 0 < ε := by linarith
  obtain ⟨δ₁, hδ₁, hP₁⟩ := hRS_s ε hε
  obtain ⟨δ₂, hδ₂, hP₂⟩ := hRS_t ε hε
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨P₁, hmesh₁⟩ := exists_taggedPartition_mesh_lt hs hδ
  obtain ⟨P₂, hmesh₂⟩ := exists_taggedPartition_mesh_lt hst hδ
  have hmesh_cat : (P₁.concat P₂).mesh < δ₂ :=
    TaggedPartition.mesh_concat_lt P₁ P₂ hδ₂
      (hmesh₁.trans_le (min_le_right _ _))
      (hmesh₂.trans_le (min_le_right _ _))
  have hmesh₁' : P₁.mesh < δ₁ := hmesh₁.trans_le (min_le_left _ _)
  have hb₁ := hP₁ P₁ hmesh₁'
  have hb₂ := hP₂ (P₁.concat P₂) hmesh_cat
  rw [rsSum_concat] at hb₂
  have hdiff_lt : rsSum φ S P₂ > V t - V s - 2 * ε := by
    have h1 : rsSum φ S P₁ < V s + ε := by linarith [(abs_lt.mp hb₁).2]
    have h2 : V t - ε < rsSum φ S P₁ + rsSum φ S P₂ := by linarith [(abs_lt.mp hb₂).1]
    linarith
  have hupper : rsSum φ S P₂ ≤ (M / m) * (varFn S t - varFn S s) := by
    unfold rsSum
    have hterm : ∀ i : Fin P₂.n,
        φ (P₂.tag i) * (S (P₂.pts i.succ) - S (P₂.pts i.castSucc)) ≤
          (M / m) * |S (P₂.pts i.succ) - S (P₂.pts i.castSucc)| := fun i => by
      have htag_st : P₂.tag i ∈ Set.Icc s t :=
        ⟨(P₂.pts_zero.symm.trans_le (P₂.mono (Fin.zero_le _))).trans (P₂.tag_mem i).1,
         (P₂.tag_mem i).2.trans ((P₂.mono (Fin.le_last _)).trans_eq P₂.pts_last)⟩
      have htag_T : P₂.tag i ∈ Set.Icc 0 T := ⟨hs.trans htag_st.1, htag_st.2.trans ht⟩
      have h1 : φ (P₂.tag i) * (S (P₂.pts i.succ) - S (P₂.pts i.castSucc)) ≤
          φ (P₂.tag i) * |S (P₂.pts i.succ) - S (P₂.pts i.castSucc)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (hphi_nonneg _ htag_T)
      have h2 : φ (P₂.tag i) ≤ M / m :=
        (hphi_le _ htag_T).trans (div_le_div_of_nonneg_right (hV_le _ htag_st) hm.le)
      have h3 : φ (P₂.tag i) * |S (P₂.pts i.succ) - S (P₂.pts i.castSucc)| ≤
          (M / m) * |S (P₂.pts i.succ) - S (P₂.pts i.castSucc)| :=
        mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      exact h1.trans h3
    calc
      ∑ i : Fin P₂.n, φ (P₂.tag i) * (S (P₂.pts i.succ) - S (P₂.pts i.castSucc))
          ≤ ∑ i : Fin P₂.n, (M / m) * |S (P₂.pts i.succ) - S (P₂.pts i.castSucc)| :=
            Finset.sum_le_sum fun i _ => hterm i
      _ = (M / m) * ∑ i : Fin P₂.n, |S (P₂.pts i.succ) - S (P₂.pts i.castSucc)| :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (M / m) * (varFn S t - varFn S s) :=
            mul_le_mul_of_nonneg_left (sum_abs_diff_le_varFn_sub hTV hs ht P₂)
              (div_nonneg hM_nonneg hm.le)
  linarith

/-- Elementary Grönwall uniqueness lemma for a continuous nondecreasing clock `A` with `A 0 = 0`. -/
theorem gronwall_zero_of_step_bound {A V : ℝ → ℝ} {T m : ℝ}
    (hT : 0 ≤ T) (hm : 0 < m)
    (hA_cont : ContinuousOn A (Set.Icc 0 T))
    (hA_mono : MonotoneOn A (Set.Icc 0 T))
    (hV_cont : ContinuousOn V (Set.Icc 0 T))
    (hV_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ V t)
    (hV0 : V 0 = 0)
    (hstep : ∀ s t M, 0 ≤ M → 0 ≤ s → s ≤ t → t ≤ T → (∀ x ∈ Set.Icc s t, V x ≤ M) →
      V t - V s ≤ (M / m) * (A t - A s)) :
    ∀ t ∈ Set.Icc 0 T, V t = 0 := by
  by_cases hT0 : T = 0
  · subst hT0
    intro t ht
    have : t = 0 := le_antisymm ht.2 ht.1
    rw [this, hV0]
  have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
  have huc : UniformContinuousOn A (Set.Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hA_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδA⟩ := huc (m / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
  have hNpos : 0 < N := by
    have : 0 < T / δ := div_pos hTpos hδ
    exact_mod_cast this.trans hN
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hstep_lt : T / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hNr]
    have := (div_lt_iff₀ hδ).mp hN
    linarith
  have hgrid : ∀ k ≤ N, ∀ t ∈ Set.Icc 0 ((k : ℝ) * (T / (N : ℝ))), V t = 0 := by
    intro k
    induction k with
    | zero =>
        intro _ t ht
        simp only [Nat.cast_zero, zero_mul] at ht
        have : t = 0 := le_antisymm ht.2 ht.1
        rw [this, hV0]
    | succ k ih =>
        intro hk
        set s := (k : ℝ) * (T / (N : ℝ))
        set u := ((k + 1 : ℕ) : ℝ) * (T / (N : ℝ))
        have hs0 : 0 ≤ s := by positivity
        have hsu : s ≤ u := by
          dsimp only [s, u]
          push_cast
          have : 0 ≤ T / (N : ℝ) := div_nonneg hT hNr.le
          linarith
        have huT : u ≤ T := by
          dsimp only [u]
          have hkr : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
          calc ((k + 1 : ℕ) : ℝ) * (T / (N : ℝ))
              ≤ (N : ℝ) * (T / (N : ℝ)) := by
                exact mul_le_mul_of_nonneg_right hkr (div_nonneg hT hNr.le)
            _ = T := mul_div_cancel₀ T hNr.ne'
        have hVs : V s = 0 := ih (Nat.le_of_succ_le hk) s ⟨hs0, le_rfl⟩
        have hsub : Set.Icc s u ⊆ Set.Icc 0 T := Set.Icc_subset_Icc hs0 huT
        have hne : (Set.Icc s u).Nonempty := Set.nonempty_Icc.mpr hsu
        obtain ⟨tstar, htstar, hmax⟩ :=
          isCompact_Icc.exists_isMaxOn hne (hV_cont.mono hsub)
        have hM_nonneg : 0 ≤ V tstar := hV_nonneg tstar (hsub htstar)
        have hdist : dist tstar s < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htstar.1)]
          have : tstar - s ≤ u - s := sub_le_sub_right htstar.2 s
          have : u - s = T / (N : ℝ) := by dsimp only [s, u]; push_cast; ring
          linarith
        have hAdiff : A tstar - A s ≤ m / 2 := by
          have := hδA tstar (hsub htstar) s ⟨hs0, hsu.trans huT⟩ hdist
          rw [Real.dist_eq] at this
          exact (le_abs_self _).trans this.le
        have hbound := hstep s tstar (V tstar) hM_nonneg hs0 htstar.1 (htstar.2.trans huT)
          (fun x hx => hmax ⟨hx.1, hx.2.trans htstar.2⟩)
        rw [hVs, sub_zero] at hbound
        have hhalf : V tstar ≤ V tstar / 2 := by
          calc V tstar
              ≤ (V tstar / m) * (A tstar - A s) := hbound
            _ ≤ (V tstar / m) * (m / 2) :=
                mul_le_mul_of_nonneg_left hAdiff (div_nonneg hM_nonneg hm.le)
            _ = V tstar / 2 := by field_simp [hm.ne']
        have hM_zero : V tstar = 0 := by linarith
        intro t ht
        by_cases hts : t ≤ s
        · exact ih (Nat.le_of_succ_le hk) t ⟨ht.1, hts⟩
        · push Not at hts
          have h1 : 0 ≤ V t := hV_nonneg t ⟨ht.1, ht.2.trans huT⟩
          have h2 : V t ≤ V tstar := hmax ⟨hts.le, ht.2⟩
          linarith
  intro t ht
  have heq : (N : ℝ) * (T / (N : ℝ)) = T := mul_div_cancel₀ T hNr.ne'
  exact hgrid N le_rfl t ⟨ht.1, ht.2.trans_eq heq.symm⟩

/-- **Exact Sufficiency Theorem (`TV(S) < ∞ ⇒ No Arbitrage without borrowing or short selling`).**
    If `S : ℝ → ℝ` satisfies `0 < m ≤ S t` on `[0, T]` and has finite total variation
    `eVariationOn S (Set.Icc 0 T) ≠ ⊤` with continuous variation clock `varFn S`,
    then every admissible self-financing strategy `(φ, ψ, V)` with `V 0 = 0` and
    `V t = ∫_0^t φ dS` (proper Riemann–Stieltjes integral) has identically zero wealth `V t = 0`,
    zero shares `φ t = 0`, and zero cash `ψ t = 0` on `[0, T]`. -/
theorem no_arbitrage_of_bounded_variation
    {S φ ψ V : ℝ → ℝ} {T m : ℝ}
    (hT : 0 ≤ T) (hm : 0 < m)
    (hTV : eVariationOn S (Set.Icc 0 T) ≠ ⊤)
    (hvar_cont : ContinuousOn (varFn S) (Set.Icc 0 T))
    (hS_pos : ∀ t ∈ Set.Icc 0 T, m ≤ S t)
    (hphi_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ φ t)
    (hpsi_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ ψ t)
    (hV_eq : ∀ t ∈ Set.Icc 0 T, V t = φ t * S t + ψ t)
    (hV_cont : ContinuousOn V (Set.Icc 0 T))
    (hV0 : V 0 = 0)
    (hRS : ∀ t ∈ Set.Icc 0 T, HasRiemannStieltjesIntegral φ S 0 t (V t)) :
    ∀ t ∈ Set.Icc 0 T, V t = 0 ∧ φ t = 0 ∧ ψ t = 0 := by
  have hV_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ V t := fun t ht => by
    rw [hV_eq t ht]
    have hS : 0 ≤ S t := hm.le.trans (hS_pos t ht)
    exact add_nonneg (mul_nonneg (hphi_nonneg t ht) hS) (hpsi_nonneg t ht)
  have hphi_le : ∀ t ∈ Set.Icc 0 T, φ t ≤ V t / m := fun t ht => by
    rw [le_div_iff₀ hm, hV_eq t ht]
    have h1 : φ t * m ≤ φ t * S t := mul_le_mul_of_nonneg_left (hS_pos t ht) (hphi_nonneg t ht)
    linarith [hpsi_nonneg t ht]
  have hvar_mono : MonotoneOn (varFn S) (Set.Icc 0 T) :=
    fun _ _ _ ht hst => varFn_mono hTV hst ht.2
  have hV_zero : ∀ t ∈ Set.Icc 0 T, V t = 0 :=
    gronwall_zero_of_step_bound hT hm hvar_cont hvar_mono hV_cont hV_nonneg hV0
      (fun s t M hM_nonneg hs hst ht hM =>
        rs_step_bound hTV hm hM_nonneg hs hst ht hphi_nonneg hphi_le hM
          (hRS s ⟨hs, hst.trans ht⟩) (hRS t ⟨hs.trans hst, ht⟩))
  intro t ht
  have hv := hV_zero t ht
  have hS := hS_pos t ht
  have hp := hphi_nonneg t ht
  have hq := hpsi_nonneg t ht
  have heq := hV_eq t ht
  have hprod_zero : φ t * S t = 0 := by nlinarith
  have hphi_zero : φ t = 0 := by
    rcases mul_eq_zero.mp hprod_zero with h | h
    · exact h
    · linarith
  have hpsi_zero : ψ t = 0 := by linarith
  exact ⟨hv, hphi_zero, hpsi_zero⟩

/-- Discrete exponential Grönwall bound for positive bounded-variation steps:
    `V_{k+1} ≤ V_k * (1 + |S_{k+1} - S_k| / m)` implies
    `V_N ≤ V_0 * exp ((1 / m) * ∑_{k=0}^{N-1} |S_{k+1} - S_k|)`. -/
theorem discrete_gronwall_bound {V S : ℕ → ℝ} {m : ℝ} (hm : 0 < m)
    (hV_nonneg : ∀ k, 0 ≤ V k)
    (hstep : ∀ k, V (k + 1) ≤ V k * (1 + |S (k + 1) - S k| / m)) :
    ∀ N, V N ≤ V 0 * Real.exp ((1 / m) * ∑ k ∈ Finset.range N, |S (k + 1) - S k|) := by
  intro N
  induction N with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, Real.exp_add, ← mul_assoc]
      have h1 : 1 + |S (n + 1) - S n| / m ≤ Real.exp ((1 / m) * |S (n + 1) - S n|) := by
        have := Real.add_one_le_exp ((1 / m) * |S (n + 1) - S n|)
        have heq : (1 / m) * |S (n + 1) - S n| + 1 = 1 + |S (n + 1) - S n| / m := by
          field_simp [hm.ne']; ring
        linarith
      calc V (n + 1)
          ≤ V n * (1 + |S (n + 1) - S n| / m) := hstep n
        _ ≤ (V 0 * Real.exp ((1 / m) * ∑ k ∈ Finset.range n, |S (k + 1) - S k|)) *
              Real.exp ((1 / m) * |S (n + 1) - S n|) :=
            mul_le_mul ih h1 (by positivity) (mul_nonneg (hV_nonneg 0) (Real.exp_pos _).le)

/-- Discrete zero-seed corollary: `V 0 = 0` forces `V N = 0` for all `N`. -/
theorem discrete_gronwall_zero {V S : ℕ → ℝ} {m : ℝ} (hm : 0 < m)
    (hV_nonneg : ∀ k, 0 ≤ V k)
    (hV0 : V 0 = 0)
    (hstep : ∀ k, V (k + 1) ≤ V k * (1 + |S (k + 1) - S k| / m)) :
    ∀ N, V N = 0 := by
  intro N
  have hb := discrete_gronwall_bound hm hV_nonneg hstep N
  rw [hV0, zero_mul] at hb
  exact le_antisymm hb (hV_nonneg N)


/-! ## Part 2: Sharp Phase-Transition Theorem over `ℝ` (`r_k = c / k`) -/

/-- Exact backward cash sequence for `r_k = c / k` (`k ≥ 1`), normalized with `C_phase c 1 = 1`:
    `C_phase c (k + 1) = C_phase c k / (1 + c / k)`. -/
noncomputable def C_phase (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k + 2 => C_phase c (k + 1) / (1 + c / ((k : ℝ) + 1))

/-- Share holding on cycle `k` (buying at `S_low = 1` spends all cash `C_phase c (k + 1)`). -/
noncomputable def a_phase (c : ℝ) (k : ℕ) : ℝ := C_phase c (k + 1)

lemma C_phase_one (c : ℝ) : C_phase c 1 = 1 := rfl

lemma C_phase_step {c : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    C_phase c (k + 1) = C_phase c k / (1 + c / (k : ℝ)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp [C_phase]

lemma C_phase_pos {c : ℝ} (hc : 0 < c) : ∀ k, 0 < C_phase c k
  | 0 => by norm_num [C_phase]
  | 1 => by norm_num [C_phase]
  | k + 2 => by
      dsimp only [C_phase]
      exact div_pos (C_phase_pos hc (k + 1)) (by positivity)

lemma a_phase_pos {c : ℝ} (hc : 0 < c) (k : ℕ) : 0 < a_phase c k :=
  C_phase_pos hc (k + 1)

lemma C_phase_mul_factor {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    C_phase c (k + 1) * (1 + c / (k : ℝ)) = C_phase c k := by
  rw [C_phase_step hk]
  have hpos : 0 < 1 + c / (k : ℝ) := by positivity
  exact div_mul_cancel₀ _ hpos.ne'

/-- Exact cycle profit telescoping identity for any `c > 0`:
    `a_phase c k * (c / k) = C_phase c k - C_phase c (k + 1)`. -/
lemma phase_cycle_profit {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    a_phase c k * (c / (k : ℝ)) = C_phase c k - C_phase c (k + 1) := by
  have h := C_phase_mul_factor hc hk
  unfold a_phase
  linarith

/-- Cumulative profit over the first `N` cycles telescopes to `1 - C_phase c (N + 1)`. -/
theorem phase_profit_telescopes {c : ℝ} (hc : 0 < c) (N : ℕ) :
    (∑ k ∈ Finset.range N, a_phase c (k + 1) * (c / ((k : ℝ) + 1))) =
      1 - C_phase c (N + 1) := by
  induction N with
  | zero => simp [C_phase_one]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hp := phase_cycle_profit hc (Nat.succ_pos n)
      push_cast at hp
      linarith

/-- Lower bound for `1 / C_phase c (N + 1)`: `1 + c * H_N ≤ 1 / C_phase c (N + 1)`. -/
lemma inv_C_phase_ge_harmonic {c : ℝ} (hc : 0 < c) (N : ℕ) :
    1 + c * (∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1)) ≤ 1 / C_phase c (N + 1) := by
  induction N with
  | zero => simp [C_phase_one]
  | succ n ih =>
      have hpos : 0 < C_phase c (n + 1) := C_phase_pos hc (n + 1)
      have hstep : 1 / C_phase c (n + 2) =
          (1 / C_phase c (n + 1)) * (1 + c / ((n : ℝ) + 1)) := by
        have hm := C_phase_step (c := c) (k := n + 1) (Nat.succ_pos n)
        have hfac : 0 < 1 + c / ((n : ℝ) + 1) := by positivity
        rw [show n + 2 = (n + 1) + 1 by omega, hm]
        push_cast
        field_simp [hpos.ne', hfac.ne']
      rw [Finset.sum_range_succ, hstep]
      have hinv_ge1 : 1 ≤ 1 / C_phase c (n + 1) := by
        have hH_nonneg : 0 ≤ ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) :=
          Finset.sum_nonneg fun k _ => by positivity
        nlinarith
      calc 1 + c * ((∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1)) + 1 / ((n : ℝ) + 1))
          = (1 + c * ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1)) + c / ((n : ℝ) + 1) := by
            ring
        _ ≤ 1 / C_phase c (n + 1) + (1 / C_phase c (n + 1)) * (c / ((n : ℝ) + 1)) := by
            have : c / ((n : ℝ) + 1) ≤ (1 / C_phase c (n + 1)) * (c / ((n : ℝ) + 1)) := by
              have hdiv : 0 ≤ c / ((n : ℝ) + 1) := by positivity
              nlinarith
            linarith
        _ = (1 / C_phase c (n + 1)) * (1 + c / ((n : ℝ) + 1)) := by ring

/-- For every `c > 0`, the seed `C_phase c (N + 1)` vanishes as `N → ∞`. -/
theorem C_phase_tendsto_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => C_phase c (N + 1)) atTop (nhds 0) := by
  have hharm : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1)) atTop atTop := by
    have hnot : ¬ Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) := by
      intro hs
      exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by
        simpa [Nat.cast_add, Nat.cast_one] using hs))
    exact not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k => by positivity) |>.mp hnot
  have hden : Tendsto (fun N : ℕ => 1 + c * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1))
      atTop atTop :=
    Filter.tendsto_atTop_add_const_left atTop 1 (hharm.const_mul_atTop hc)
  have hinv_tendsto : Tendsto (fun N : ℕ => 1 / (1 + c * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1)))
      atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden
  refine squeeze_zero (fun N => (C_phase_pos hc (N + 1)).le) (fun N => ?_) hinv_tendsto
  have hlb := inv_C_phase_ge_harmonic hc N
  have hposC : 0 < C_phase c (N + 1) := C_phase_pos hc (N + 1)
  have hposD : 0 < 1 + c * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) := by
    have : 0 ≤ ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) :=
      Finset.sum_nonneg fun k _ => by positivity
    nlinarith
  have := (le_div_iff₀ hposC).mp hlb
  exact (le_div_iff₀ hposD).mpr (by linarith)

/-- **Divergent regime (`0 < c ≤ 1`):** exact lower bound `1 / k ≤ C_phase c k` for all `k ≥ 1`. -/
lemma C_phase_ge_one_div {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∀ k : ℕ, 1 ≤ k → (1 : ℝ) / (k : ℝ) ≤ C_phase c k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
      simp [C_phase_one]
  | succ m hm ih =>
      rw [C_phase_step hm]
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hfac_pos : 0 < 1 + c / (m : ℝ) := by positivity
      have hfac_le : 1 + c / (m : ℝ) ≤ ((m : ℝ) + 1) / (m : ℝ) := by
        have h1 : c / (m : ℝ) ≤ 1 / (m : ℝ) := div_le_div_of_nonneg_right hc1 hmpos.le
        have h2 : 1 + (1 : ℝ) / (m : ℝ) = ((m : ℝ) + 1) / (m : ℝ) := by
          field_simp [hmpos.ne']
        linarith
      calc (1 : ℝ) / ((m + 1 : ℕ) : ℝ)
          = ((1 : ℝ) / (m : ℝ)) / (((m : ℝ) + 1) / (m : ℝ)) := by
            push_cast
            field_simp [hmpos.ne']
        _ ≤ ((1 : ℝ) / (m : ℝ)) / (1 + c / (m : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) hfac_pos hfac_le
        _ ≤ C_phase c m / (1 + c / (m : ℝ)) :=
            div_le_div_of_nonneg_right ih hfac_pos.le

/-- **Phase transition (divergent side):** for `0 < c ≤ 1`, `TV(φ) = ∑ 2 a_phase c (k+1)` diverges. -/
theorem phase_divergent_of_le_one {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ¬ Summable (fun k : ℕ => 2 * a_phase c (k + 1)) := by
  intro hs
  have hsub : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hs.mul_left (1 / 2))
    unfold a_phase
    have hlb := C_phase_ge_one_div hc hc1 (k + 2) (by omega)
    push_cast at hlb
    linarith
  have hshift : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ))) := by
    exact (summable_nat_add_iff 2).mp (by
      refine hsub.congr fun k => ?_
      push_cast; ring)
  exact Real.not_summable_one_div_natCast hshift

/-- Elementary ratio comparison: for `1 < p < c` and `k ≥ p * c / (c - p)`,
    `((k + 1) / k) ^ p ≤ 1 + c / k`. -/
lemma rpow_step_le_factor {c p : ℝ} (hc : 1 < c) (hp1 : 1 < p) (hpc : p < c)
    {k : ℕ} (hk : 1 ≤ k) (hbig : p * c ≤ (c - p) * (k : ℝ)) :
    (((k : ℝ) + 1) / (k : ℝ)) ^ p ≤ 1 + c / (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hLpos : 0 < ((k : ℝ) + 1) / (k : ℝ) := by positivity
  have hRpos : 0 < 1 + c / (k : ℝ) := by positivity
  have hlog_lhs : Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ 1 / (k : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hLpos
    have heq : ((k : ℝ) + 1) / (k : ℝ) - 1 = 1 / (k : ℝ) := by field_simp [hkpos.ne']; ring
    linarith
  have hlog_rhs : c / ((k : ℝ) + c) ≤ Real.log (1 + c / (k : ℝ)) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hRpos)
    rw [Real.log_inv] at h
    have heq : 1 - (1 + c / (k : ℝ))⁻¹ = c / ((k : ℝ) + c) := by
      have hkc : (k : ℝ) + c ≠ 0 := by linarith
      field_simp [hkpos.ne', hRpos.ne', hkc]
      ring
    linarith
  have hmid : p * (1 / (k : ℝ)) ≤ c / ((k : ℝ) + c) := by
    have hkc : 0 < (k : ℝ) + c := by linarith
    rw [show p * (1 / (k : ℝ)) = p / (k : ℝ) by ring, div_le_div_iff₀ hkpos hkc]
    linarith
  have hlog_ineq : p * Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ Real.log (1 + c / (k : ℝ)) := by
    have hp0 : 0 ≤ p := by linarith
    calc p * Real.log (((k : ℝ) + 1) / (k : ℝ))
        ≤ p * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hlog_lhs hp0
      _ ≤ c / ((k : ℝ) + c) := hmid
      _ ≤ Real.log (1 + c / (k : ℝ)) := hlog_rhs
  have hexp := Real.exp_le_exp.mpr hlog_ineq
  rw [Real.exp_log hRpos] at hexp
  rwa [Real.rpow_def_of_pos hLpos, mul_comm]

/-- **Phase transition (convergent side):** for `c > 1`, `TV(φ) = ∑ 2 a_phase c (k+1)` converges. -/
theorem phase_convergent_of_one_lt {c : ℝ} (hc : 1 < c) :
    Summable (fun k : ℕ => 2 * a_phase c (k + 1)) := by
  have hc0 : 0 < c := by linarith
  set p := (1 + c) / 2 with hp_def
  have hp1 : 1 < p := by linarith
  have hpc : p < c := by linarith
  obtain ⟨K0, hK0_gt⟩ := exists_nat_gt (p * c / (c - p))
  have hK0_ge1 : 1 ≤ K0 := by
    have hpos : 0 < p * c / (c - p) := div_pos (mul_pos (by linarith) hc0) (by linarith)
    exact_mod_cast hpos.trans hK0_gt
  have hK0_big : p * c ≤ (c - p) * (K0 : ℝ) := by
    have := (div_lt_iff₀ (by linarith : 0 < c - p)).mp hK0_gt
    linarith
  have hbound : ∀ n : ℕ,
      C_phase c (K0 + n) ≤ C_phase c K0 * (K0 : ℝ) ^ p / (((K0 + n : ℕ) : ℝ) ^ p) := by
    intro n
    induction n with
    | zero =>
        have hK0pos : (0 : ℝ) < (K0 : ℝ) := by exact_mod_cast hK0_ge1
        have hrpow_ne : (K0 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos hK0pos p).ne'
        simp [mul_div_cancel_right₀ _ hrpow_ne]
    | succ n ih =>
        set k := K0 + n
        have hk1 : 1 ≤ k := by omega
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
        have hbig : p * c ≤ (c - p) * (k : ℝ) := by
          have : (K0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show K0 ≤ k by omega)
          nlinarith
        have hstep_fac := rpow_step_le_factor hc hp1 hpc hk1 hbig
        have hdiv_pos : 0 < (((k : ℝ) + 1) / (k : ℝ)) ^ p := by positivity
        rw [show K0 + (n + 1) = k + 1 by omega, C_phase_step hk1]
        have h1 : C_phase c k / (1 + c / (k : ℝ)) ≤
            C_phase c k / (((k : ℝ) + 1) / (k : ℝ)) ^ p :=
          div_le_div_of_nonneg_left (C_phase_pos hc0 k).le hdiv_pos hstep_fac
        have h2 : C_phase c k / (((k : ℝ) + 1) / (k : ℝ)) ^ p ≤
            (C_phase c K0 * (K0 : ℝ) ^ p / ((k : ℝ) ^ p)) / (((k : ℝ) + 1) / (k : ℝ)) ^ p :=
          div_le_div_of_nonneg_right ih hdiv_pos.le
        have h3 : (C_phase c K0 * (K0 : ℝ) ^ p / ((k : ℝ) ^ p)) / (((k : ℝ) + 1) / (k : ℝ)) ^ p =
            C_phase c K0 * (K0 : ℝ) ^ p / (((k + 1 : ℕ) : ℝ) ^ p) := by
          rw [Real.div_rpow hk1pos.le hkpos.le]
          push_cast
          have hp_k : (k : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos hkpos p).ne'
          have hp_k1 : ((k : ℝ) + 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos hk1pos p).ne'
          field_simp [hp_k, hp_k1]
        exact h1.trans (h2.trans_eq h3)
  have hp_summ : Summable (fun n : ℕ => (1 : ℝ) / (((K0 + n : ℕ) : ℝ) ^ p)) := by
    have hbase := Real.summable_one_div_nat_rpow.mpr hp1
    have hshift := (summable_nat_add_iff K0).mpr hbase
    refine hshift.congr fun n => ?_
    simp [add_comm]
  have htail : Summable (fun n : ℕ => C_phase c (K0 + n)) := by
    refine Summable.of_nonneg_of_le (fun n => (C_phase_pos hc0 _).le) (fun n => ?_)
      (hp_summ.mul_left (C_phase c K0 * (K0 : ℝ) ^ p))
    have hb := hbound n
    calc C_phase c (K0 + n)
        ≤ C_phase c K0 * (K0 : ℝ) ^ p / (((K0 + n : ℕ) : ℝ) ^ p) := hb
      _ = C_phase c K0 * (K0 : ℝ) ^ p * ((1 : ℝ) / (((K0 + n : ℕ) : ℝ) ^ p)) := by ring
  have hC_summ : Summable (fun k : ℕ => C_phase c k) := by
    rw [← summable_nat_add_iff K0]
    refine htail.congr fun n => ?_
    simp [add_comm]
  have ha_summ : Summable (fun k : ℕ => a_phase c (k + 1)) := by
    have h2 := (summable_nat_add_iff 2).mpr hC_summ
    refine h2.congr fun k => ?_
    simp [a_phase]
  exact ha_summ.mul_left 2

/-- **Sharp Phase-Transition Theorem over `ℝ` (`r_k = c / k`).**
    For every `c > 0`, the total variation series `∑ 2 a_phase c (k + 1)` converges
    if and only if `c > 1`. -/
theorem phase_transition_iff {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ => 2 * a_phase c (k + 1)) ↔ 1 < c := by
  constructor
  · intro hs
    by_contra hle
    exact phase_divergent_of_le_one hc (not_lt.mp hle) hs
  · exact phase_convergent_of_one_lt

end LukkarinenPakkanen2016Suff
