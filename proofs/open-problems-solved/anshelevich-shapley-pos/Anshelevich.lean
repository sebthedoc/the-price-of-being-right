/-
Price of stability of undirected Shapley network design games:
lower bound 8,220,618,327 / 3,430,544,777 via the 5-chord gadget (p = 5, m = 9, k = 6).

The game-theoretic foundations, the two-terminal cut lemmas, the recursive block construction and
the block induction (Parts 1, 3-7, and the path-generation code of Part 2) are adapted from
TruthMines (https://github.com/tomato414941/truth-mines, commit 1ff5b838c9bf,
TruthMines/Core/GameTheory/ShapleyNetworkDesign.lean and Results/ShapleyNetworkDesignPoS),
Copyright (c) 2026 tomato414941, MIT License (text in LICENSE-truth-mines next to this file).
There the gadget is p = 4, m = 7. Here it is replaced by p = 5, m = 9, with a new finite
certificate (Part 2) and new headline theorems (Part 8).
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Basic.Real.Pointwise
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace AnshelevichPoS

open Finset SimpleGraph
open scoped Pointwise

/-! # Part 1: finite undirected Shapley network design games -/

open Finset SimpleGraph

/-- Every simple path in a finite simple graph is finite via Mathlib's
`SimpleGraph.Path.instFintype`. -/
lemma path_finite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u v : V) :
    Finite (G.Path u v) := by
  classical
  exact Finite.of_fintype (G.Path u v)

section Parity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertex degree in `SimpleGraph.fromEdgeSet (F : Set (Sym2 V))` written explicitly as a finite
neighbor count. -/
def edgeSetDeg (F : Finset (Sym2 V)) (x : V) : ℕ :=
  (univ.filter fun y : V ↦ s(x, y) ∈ F ∧ x ≠ y).card

lemma fromEdgeSet_degree_eq (F : Finset (Sym2 V)) (x : V)
    [DecidableRel (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Adj] :
    (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).degree x = edgeSetDeg F x := by
  unfold edgeSetDeg
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp [mem_neighborFinset, fromEdgeSet_adj]

/-- `edgeSetDeg F x` counts the non-diagonal edges in `F` incident to `x`, via Mathlib's
`card_incidenceFinset_eq_degree` and `incidenceFinset_eq_filter`. -/
lemma edgeSetDeg_eq_card_filter (F : Finset (Sym2 V)) (x : V) :
    edgeSetDeg F x = (F.filter fun e : Sym2 V ↦ x ∈ e ∧ ¬ e.IsDiag).card := by
  classical
  let K := SimpleGraph.fromEdgeSet (F : Set (Sym2 V))
  rw [← fromEdgeSet_degree_eq F x, ← K.card_incidenceFinset_eq_degree,
    K.incidenceFinset_eq_filter]
  congr 1
  ext e
  simp [K, mem_edgeFinset, edgeSet_fromEdgeSet]
  tauto

/-- Along any duplicate-free edge walk (trail) from `a` to `b`, `edgeSetDeg` is odd at `x`
if and only if `(x = a) ↔ (x ≠ b)`, bridged directly to `Walk.IsTrail.even_countP_edges_iff`. -/
lemma odd_edgeSetDeg_trail {H : SimpleGraph V} {a b : V} (p : H.Walk a b)
    (hp : p.IsTrail) (x : V) :
    Odd (edgeSetDeg p.edges.toFinset x) ↔ ((x = a) ↔ (x ≠ b)) := by
  have hto : p.edges.toFinset = hp.edgesFinset := by
    ext e
    simp
  have hfilt :
      (hp.edgesFinset.filter fun e : Sym2 V ↦ x ∈ e ∧ ¬ e.IsDiag) =
        hp.edgesFinset.filter (fun e : Sym2 V ↦ x ∈ e) := by
    apply filter_congr
    intro e he
    have heH : e ∈ H.edgeSet := p.edges_subset_edgeSet (by simpa using he)
    simp [H.not_isDiag_of_mem_edgeSet heH]
  have hdeg : edgeSetDeg p.edges.toFinset x = p.edges.countP (fun e ↦ x ∈ e) := by
    rw [edgeSetDeg_eq_card_filter, hto, hfilt]
    rw [← Multiset.coe_countP, Multiset.countP_eq_card_filter]
    rfl
  rw [hdeg, ← Nat.not_even_iff_odd, hp.even_countP_edges_iff x]
  by_cases ha : x = a <;> by_cases hb : x = b <;> subst_vars <;> tauto

/-- Symmetric difference with an even-degree edge set preserves degree parity at every vertex. -/
lemma odd_edgeSetDeg_symmDiff_of_even {F₁ F₂ : Finset (Sym2 V)}
    (heven : ∀ x : V, ¬ Odd (edgeSetDeg F₂ x)) (x : V) :
    Odd (edgeSetDeg (symmDiff F₁ F₂) x) ↔ Odd (edgeSetDeg F₁ x) := by
  unfold edgeSetDeg at heven ⊢
  set S₁ := univ.filter (fun y : V ↦ s(x, y) ∈ F₁ ∧ x ≠ y)
  set S₂ := univ.filter (fun y : V ↦ s(x, y) ∈ F₂ ∧ x ≠ y)
  have hsd :
      univ.filter (fun y : V ↦ s(x, y) ∈ symmDiff F₁ F₂ ∧ x ≠ y) = symmDiff S₁ S₂ := by
    ext y
    simp only [S₁, S₂, mem_symmDiff, mem_filter, mem_univ, true_and]
    tauto
  rw [hsd]
  have hcard : (symmDiff S₁ S₂).card + 2 * (S₁ ∩ S₂).card = S₁.card + S₂.card := by
    have h1 : symmDiff S₁ S₂ = (S₁ \ S₂) ∪ (S₂ \ S₁) := rfl
    have hdisj : Disjoint (S₁ \ S₂) (S₂ \ S₁) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact (mem_sdiff.mp hz2).2 (mem_sdiff.mp hz1).1
    rw [h1, card_union_of_disjoint hdisj]
    have hc1 := card_sdiff_add_card_inter S₁ S₂
    have hc2 := card_sdiff_add_card_inter S₂ S₁
    rw [inter_comm S₂ S₁] at hc2
    omega
  have hev2 : Even S₂.card := Nat.not_odd_iff_even.mp (heven x)
  rcases hev2 with ⟨k, hk⟩
  constructor <;> rintro ⟨m, hm⟩
  · refine ⟨m + (S₁ ∩ S₂).card - k, ?_⟩
    omega
  · refine ⟨m + k - (S₁ ∩ S₂).card, ?_⟩
    omega

/-- If `s` and `t` are the only possible odd-degree vertices of `K := fromEdgeSet ↑F` and `s` has
odd degree, then `K.Reachable s t` (automatic when `s = t`, and by the Handshaking Lemma on the
connected component of `s` when `s ≠ t`). -/
lemma reachable_of_unique_odd_pair {F : Finset (Sym2 V)} {s t : V}
    (hodd : ∀ x : V, Odd (edgeSetDeg F x) ↔ (x = s ∨ x = t)) :
    (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable s t := by
  classical
  let K := SimpleGraph.fromEdgeSet (F : Set (Sym2 V))
  let c := K.connectedComponentMk s
  let Kc := K.induce c.supp
  have hdeg_eq : ∀ v : c.supp, Kc.degree v = K.degree v.1 := by
    intro v
    apply K.degree_induce_of_neighborSet_subset
    intro y hy
    rw [ConnectedComponent.mem_supp_iff]
    exact (ConnectedComponent.sound ⟨hy.symm.toWalk⟩).trans
      ((ConnectedComponent.mem_supp_iff c v.1).mp v.2)
  let s_c : c.supp := ⟨s, by simp [c, ConnectedComponent.mem_supp_iff]⟩
  have hs_odd : Odd (Kc.degree s_c) := by
    rw [hdeg_eq s_c, fromEdgeSet_degree_eq]
    exact (hodd s).mpr (Or.inl rfl)
  obtain ⟨w_c, hw_ne, hw_odd⟩ := Kc.exists_ne_odd_degree_of_exists_odd_degree s_c hs_odd
  have hw_odd' : Odd (edgeSetDeg F w_c.1) := by
    rw [← fromEdgeSet_degree_eq, ← hdeg_eq w_c]
    exact hw_odd
  have hw_or : w_c.1 = s ∨ w_c.1 = t := (hodd w_c.1).mp hw_odd'
  have hw_ne_s : w_c.1 ≠ s := fun h ↦ hw_ne (Subtype.ext h)
  have hwt : w_c.1 = t := hw_or.resolve_left hw_ne_s
  have ht_supp : t ∈ c.supp := hwt ▸ w_c.2
  have ht_mk : K.connectedComponentMk t = c := by
    simpa [ConnectedComponent.mem_supp_iff] using ht_supp
  exact ConnectedComponent.exact ht_mk.symm

end Parity

/-- An undirected Shapley network design game on a finite simple graph `graph : SimpleGraph V`
with nonnegative edge costs and reachable terminal pairs `(src i, dst i)` for each player `i`. -/
structure ShapleyNetworkGame (V Player : Type*) [Fintype V] [DecidableEq V]
    [Fintype Player] [DecidableEq Player] where
  graph : SimpleGraph V
  cost : Sym2 V → ℝ
  cost_nonneg : ∀ e, 0 ≤ cost e
  src : Player → V
  dst : Player → V
  reachable : ∀ i, graph.Reachable (src i) (dst i)

namespace ShapleyNetworkGame

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-- A pure strategy profile assigns to each player `i` a simple path from `src i` to `dst i`. -/
abbrev Profile : Type _ := ∀ i : Player, G.graph.Path (G.src i) (G.dst i)

instance profile_nonempty : Nonempty G.Profile := by
  classical
  exact ⟨fun i ↦ ⟨(G.reachable i).exists_isPath.choose, (G.reachable i).exists_isPath.choose_spec⟩⟩

instance profile_finite : Finite G.Profile := by
  have : ∀ i : Player, Finite (G.graph.Path (G.src i) (G.dst i)) :=
    fun i ↦ path_finite G.graph (G.src i) (G.dst i)
  exact Pi.finite

/-- Set of edges traversed by a path `p`, as a `Finset`. -/
def pathEdgeFinset {u v : V} (p : G.graph.Path u v) : Finset (Sym2 V) :=
  p.1.edges.toFinset

lemma mem_pathEdgeFinset {u v : V} (p : G.graph.Path u v) (e : Sym2 V) :
    e ∈ G.pathEdgeFinset p ↔ e ∈ p.1.edges :=
  List.mem_toFinset

lemma pathEdgeFinset_subset_edgeFinset [DecidableRel G.graph.Adj]
    {u v : V} (p : G.graph.Path u v) :
    G.pathEdgeFinset p ⊆ G.graph.edgeFinset := by
  intro e he
  rw [mem_edgeFinset]
  exact Walk.edges_subset_edgeSet p.1 ((G.mem_pathEdgeFinset p e).mp he)

/-- Number of players using edge `e` under strategy profile `σ`. -/
def edgeLoad (σ : G.Profile) (e : Sym2 V) : ℕ :=
  (univ.filter fun i : Player ↦ e ∈ G.pathEdgeFinset (σ i)).card

lemma edgeLoad_pos_of_mem {σ : G.Profile} {i : Player} {e : Sym2 V}
    (he : e ∈ G.pathEdgeFinset (σ i)) :
    0 < G.edgeLoad σ e :=
  Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, he⟩⟩

lemma edgeLoad_le_card (σ : G.Profile) (e : Sym2 V) :
    G.edgeLoad σ e ≤ Fintype.card Player := by
  unfold edgeLoad
  exact (card_filter_le _ _).trans (by simp)

/-- Under Shapley fair cost sharing, player `i` pays `∑_{e ∈ σ_i} cost(e) / edgeLoad(σ, e)`. -/
noncomputable def playerCost (σ : G.Profile) (i : Player) : ℝ :=
  ∑ e ∈ G.pathEdgeFinset (σ i), G.cost e / (G.edgeLoad σ e : ℝ)

/-- Total cost of all edges used by at least one player under `σ`. -/
noncomputable def socialCost (σ : G.Profile) : ℝ := by
  classical
  exact ∑ e ∈ G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ e), G.cost e

lemma socialCost_nonneg (σ : G.Profile) : 0 ≤ G.socialCost σ := by
  classical
  unfold socialCost
  exact sum_nonneg fun e _ ↦ G.cost_nonneg e

/-- A profile `σ` is a pure Nash equilibrium if no player can strictly reduce their payment by
unilaterally deviating to another simple path between their terminals. -/
def IsPureNash (σ : G.Profile) : Prop :=
  ∀ (i : Player) (p' : G.graph.Path (G.src i) (G.dst i)),
    G.playerCost σ i ≤ G.playerCost (Function.update σ i p') i

/-- `n`-th harmonic number `H_n = ∑_{r=1}^n 1/r`. -/
noncomputable def harmonicSum : ℕ → ℝ
  | 0 => 0
  | n + 1 => harmonicSum n + 1 / ((n + 1 : ℕ) : ℝ)

lemma harmonicSum_succ_sub (m : ℕ) :
    harmonicSum (m + 1) - harmonicSum m = 1 / ((m + 1 : ℕ) : ℝ) := by
  simp [harmonicSum]

/-- `harmonicSum n` agrees with the real cast of Mathlib's `harmonic n : ℚ`. -/
lemma harmonicSum_eq_harmonic (n : ℕ) : harmonicSum n = (harmonic n : ℝ) := by
  induction n with
  | zero => simp [harmonicSum]
  | succ i ih =>
    rw [harmonicSum, ih, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, one_div]

lemma harmonicSum_one : harmonicSum 1 = 1 := by
  simp [harmonicSum]

lemma harmonicSum_mono : Monotone harmonicSum := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [harmonicSum]
  exact le_add_of_nonneg_right (by positivity)

lemma harmonicSum_nonneg (n : ℕ) : 0 ≤ harmonicSum n :=
  harmonicSum_mono (Nat.zero_le n)

lemma one_le_harmonicSum {n : ℕ} (hn : 1 ≤ n) : 1 ≤ harmonicSum n := by
  calc (1 : ℝ) = harmonicSum 1 := harmonicSum_one.symm
    _ ≤ harmonicSum n := harmonicSum_mono hn

lemma harmonicSum_add_le (a b : ℕ) : harmonicSum (a + b) ≤ harmonicSum a + harmonicSum b := by
  induction b with
  | zero => simp [harmonicSum]
  | succ k ih =>
    rw [Nat.add_succ, harmonicSum, harmonicSum]
    have hinv : (1 : ℝ) / ((a + k + 1 : ℕ) : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
      gcongr
      omega
    linarith

/-- Rosenthal's exact potential `Φ(σ) = ∑_{e ∈ E(G)} cost(e) · H_{edgeLoad(σ, e)}`. -/
noncomputable def rosenthalPotential (σ : G.Profile) : ℝ := by
  classical
  exact ∑ e ∈ G.graph.edgeFinset, G.cost e * harmonicSum (G.edgeLoad σ e)

/-- For any strategy profile `σ`, `socialCost σ ≤ rosenthalPotential σ`. -/
lemma socialCost_le_rosenthalPotential (σ : G.Profile) :
    G.socialCost σ ≤ G.rosenthalPotential σ := by
  classical
  unfold socialCost rosenthalPotential
  rw [sum_filter]
  refine sum_le_sum fun e _ ↦ ?_
  split_ifs with h
  · have h1 : (1 : ℝ) ≤ harmonicSum (G.edgeLoad σ e) := one_le_harmonicSum h
    nlinarith [G.cost_nonneg e]
  · exact mul_nonneg (G.cost_nonneg e) (harmonicSum_nonneg _)

/-- For any strategy profile `σ`, `rosenthalPotential σ ≤ H_n * socialCost σ`. -/
lemma rosenthalPotential_le_harmonicSum_mul_socialCost (σ : G.Profile) :
    G.rosenthalPotential σ ≤ harmonicSum (Fintype.card Player) * G.socialCost σ := by
  classical
  unfold rosenthalPotential socialCost
  rw [mul_sum, sum_filter]
  refine sum_le_sum fun e _ ↦ ?_
  by_cases h : 0 < G.edgeLoad σ e
  · simp only [h, ↓reduceIte]
    have hH : harmonicSum (G.edgeLoad σ e) ≤ harmonicSum (Fintype.card Player) :=
      harmonicSum_mono (G.edgeLoad_le_card σ e)
    nlinarith [G.cost_nonneg e]
  · have h0 : G.edgeLoad σ e = 0 := Nat.eq_zero_of_not_pos h
    simp [h0, harmonicSum]

/-- Load of edge `e` among players other than `i`. -/
def edgeLoadOther (σ : G.Profile) (i : Player) (e : Sym2 V) : ℕ :=
  ((univ.erase i).filter fun j : Player ↦ e ∈ G.pathEdgeFinset (σ j)).card

lemma edgeLoad_eq_edgeLoadOther_add (σ : G.Profile) (i : Player) (e : Sym2 V) :
    G.edgeLoad σ e =
      G.edgeLoadOther σ i e + (if e ∈ G.pathEdgeFinset (σ i) then 1 else 0) := by
  unfold edgeLoad edgeLoadOther
  have huniv : (univ : Finset Player) = insert i (univ.erase i) :=
    (insert_erase (mem_univ i)).symm
  conv_lhs => rw [huniv, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · simp

lemma edgeLoadOther_update (σ : G.Profile) (i : Player)
    (p' : G.graph.Path (G.src i) (G.dst i)) (e : Sym2 V) :
    G.edgeLoadOther (Function.update σ i p') i e = G.edgeLoadOther σ i e := by
  unfold edgeLoadOther
  congr 1
  apply filter_congr
  intro j hj
  have hne : j ≠ i := ne_of_mem_erase hj
  simp [Function.update, hne]

/-- Exact potential identity: unilateral change in `rosenthalPotential` equals the deviating
player's change in `playerCost`. -/
theorem rosenthalPotential_update_sub (σ : G.Profile) (i : Player)
    (p' : G.graph.Path (G.src i) (G.dst i)) :
    G.rosenthalPotential (Function.update σ i p') - G.rosenthalPotential σ =
      G.playerCost (Function.update σ i p') i - G.playerCost σ i := by
  classical
  let σ' := Function.update σ i p'
  unfold rosenthalPotential playerCost
  have hsub_σ : G.pathEdgeFinset (σ i) ⊆ G.graph.edgeFinset :=
    G.pathEdgeFinset_subset_edgeFinset (σ i)
  have hsub_p' : G.pathEdgeFinset (σ' i) ⊆ G.graph.edgeFinset :=
    G.pathEdgeFinset_subset_edgeFinset (σ' i)
  have hL :
      (∑ e ∈ G.pathEdgeFinset (σ' i), G.cost e / (G.edgeLoad σ' e : ℝ)) =
        ∑ e ∈ G.graph.edgeFinset,
          if e ∈ G.pathEdgeFinset (σ' i) then G.cost e / (G.edgeLoad σ' e : ℝ) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub_p']
  have hR :
      (∑ e ∈ G.pathEdgeFinset (σ i), G.cost e / (G.edgeLoad σ e : ℝ)) =
        ∑ e ∈ G.graph.edgeFinset,
          if e ∈ G.pathEdgeFinset (σ i) then G.cost e / (G.edgeLoad σ e : ℝ) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub_σ]
  rw [hL, hR, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  have h1 := G.edgeLoad_eq_edgeLoadOther_add σ' i e
  have h2 := G.edgeLoad_eq_edgeLoadOther_add σ i e
  have hoth : G.edgeLoadOther σ' i e = G.edgeLoadOther σ i e :=
    G.edgeLoadOther_update σ i p' e
  rw [hoth] at h1
  set m := G.edgeLoadOther σ i e
  by_cases hp' : e ∈ G.pathEdgeFinset (σ' i) <;> by_cases hσ : e ∈ G.pathEdgeFinset (σ i)
  · simp only [hp', hσ, ↓reduceIte] at h1 h2 ⊢
    rw [h1, h2]
    ring
  · simp only [hp', hσ, ↓reduceIte] at h1 h2 ⊢
    rw [h1, h2, add_zero]
    have hs := harmonicSum_succ_sub m
    push_cast at hs ⊢
    calc G.cost e * harmonicSum (m + 1) - G.cost e * harmonicSum m
        = G.cost e * (harmonicSum (m + 1) - harmonicSum m) := by ring
      _ = G.cost e * (1 / ((m : ℝ) + 1)) := by rw [hs]
      _ = G.cost e / ((m : ℝ) + 1) - 0 := by ring
  · simp only [hp', hσ, ↓reduceIte] at h1 h2 ⊢
    rw [h1, h2, add_zero]
    have hs := harmonicSum_succ_sub m
    push_cast at hs ⊢
    calc G.cost e * harmonicSum m - G.cost e * harmonicSum (m + 1)
        = -(G.cost e * (harmonicSum (m + 1) - harmonicSum m)) := by ring
      _ = -(G.cost e * (1 / ((m : ℝ) + 1))) := by rw [hs]
      _ = 0 - G.cost e / ((m : ℝ) + 1) := by ring
  · simp only [hp', hσ, ↓reduceIte] at h1 h2 ⊢
    rw [h1, h2]
    ring

/-- Predicate that `σ` globally minimizes Rosenthal's potential over all strategy profiles. -/
def IsRosenthalMinimizer (σ : G.Profile) : Prop :=
  ∀ τ : G.Profile, G.rosenthalPotential σ ≤ G.rosenthalPotential τ

/-- Any global minimizer of Rosenthal's potential is a pure Nash equilibrium. -/
theorem IsRosenthalMinimizer.isPureNash {G : ShapleyNetworkGame V Player} {σ : G.Profile}
    (hMin : G.IsRosenthalMinimizer σ) : G.IsPureNash σ := by
  intro i p'
  have hle := hMin (Function.update σ i p')
  have hsub := G.rosenthalPotential_update_sub σ i p'
  linarith

/-- Every finite undirected Shapley network design game admits a global minimizer of Rosenthal's
potential. -/
theorem exists_rosenthalMinimizer : ∃ σ : G.Profile, G.IsRosenthalMinimizer σ := by
  classical
  let _ : Fintype G.Profile := Fintype.ofFinite G.Profile
  obtain ⟨σ₀, _, hmin⟩ :=
    exists_min_image (univ : Finset G.Profile) G.rosenthalPotential univ_nonempty
  exact ⟨σ₀, fun τ ↦ hmin τ (mem_univ τ)⟩

/-- Every finite undirected Shapley network design game possesses at least one pure Nash
equilibrium (attained at any global minimizer of `rosenthalPotential`). -/
theorem exists_isPureNash : ∃ σ : G.Profile, G.IsPureNash σ := by
  obtain ⟨σ₀, hmin⟩ := G.exists_rosenthalMinimizer
  exact ⟨σ₀, hmin.isPureNash⟩

/-- Minimum social cost over all feasible strategy profiles. -/
noncomputable def optSocialCost : ℝ :=
  sInf (Set.range G.socialCost)

/-- Minimum social cost over all pure Nash equilibria. -/
noncomputable def bestNashSocialCost : ℝ :=
  sInf (G.socialCost '' {σ : G.Profile | G.IsPureNash σ})

/-- The price of stability `PoS(G) = bestNashSocialCost(G) / optSocialCost(G)`. -/
noncomputable def priceOfStability : ℝ :=
  G.bestNashSocialCost / G.optSocialCost

lemma optSocialCost_le (σ : G.Profile) : G.optSocialCost ≤ G.socialCost σ := by
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨τ, rfl⟩; exact G.socialCost_nonneg τ⟩
  · exact ⟨σ, rfl⟩

lemma exists_optSocialCost_eq : ∃ σ : G.Profile, G.socialCost σ = G.optSocialCost := by
  classical
  let _ : Fintype G.Profile := Fintype.ofFinite G.Profile
  obtain ⟨σ₀, _, hmin⟩ :=
    exists_min_image (univ : Finset G.Profile) G.socialCost univ_nonempty
  refine ⟨σ₀, le_antisymm ?_ (G.optSocialCost_le σ₀)⟩
  apply le_csInf (Set.range_nonempty G.socialCost)
  rintro _ ⟨τ, rfl⟩
  exact hmin τ (mem_univ τ)

lemma optSocialCost_nonneg : 0 ≤ G.optSocialCost := by
  obtain ⟨σ, h⟩ := G.exists_optSocialCost_eq
  exact h ▸ G.socialCost_nonneg σ

lemma le_bestNashSocialCost {B : ℝ}
    (hB : ∀ σ : G.Profile, G.IsPureNash σ → B ≤ G.socialCost σ) :
    B ≤ G.bestNashSocialCost := by
  obtain ⟨σ₀, h₀⟩ := G.exists_isPureNash
  have hne : (G.socialCost '' {σ : G.Profile | G.IsPureNash σ}).Nonempty :=
    ⟨G.socialCost σ₀, σ₀, h₀, rfl⟩
  apply le_csInf hne
  rintro _ ⟨τ, hτ, rfl⟩
  exact hB τ hτ

lemma bestNashSocialCost_le {σ : G.Profile} (hσ : G.IsPureNash σ) :
    G.bestNashSocialCost ≤ G.socialCost σ := by
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨ρ, _, rfl⟩; exact G.socialCost_nonneg ρ⟩
  · exact ⟨σ, hσ, rfl⟩

/-- Lower-bound certificate for `priceOfStability`: if every profile has positive social cost,
some feasible profile has social cost at most `C_opt > 0`, and every pure Nash equilibrium has
social cost at least `C_ne`, then `C_ne / C_opt ≤ G.priceOfStability`. -/
theorem div_le_priceOfStability
    {C_ne C_opt : ℝ}
    (hpos : ∀ σ : G.Profile, 0 < G.socialCost σ)
    (hopt : ∃ σ_opt : G.Profile, G.socialCost σ_opt ≤ C_opt)
    (hne : ∀ σ_ne : G.Profile, G.IsPureNash σ_ne → C_ne ≤ G.socialCost σ_ne)
    (hCne : 0 ≤ C_ne) :
    C_ne / C_opt ≤ G.priceOfStability := by
  obtain ⟨σ_min, hmin_eq⟩ := G.exists_optSocialCost_eq
  have hopt_pos : 0 < G.optSocialCost := by
    rw [← hmin_eq]
    exact hpos σ_min
  obtain ⟨σ_opt, hσ_opt⟩ := hopt
  have hopt_le : G.optSocialCost ≤ C_opt := (G.optSocialCost_le σ_opt).trans hσ_opt
  have hCopt_pos : 0 < C_opt := hopt_pos.trans_le hopt_le
  have hbest_ge : C_ne ≤ G.bestNashSocialCost := G.le_bestNashSocialCost hne
  unfold priceOfStability
  calc C_ne / C_opt
      ≤ C_ne / G.optSocialCost :=
        div_le_div_of_nonneg_left hCne hopt_pos hopt_le
    _ ≤ G.bestNashSocialCost / G.optSocialCost :=
        div_le_div_of_nonneg_right hbest_ge hopt_pos.le

/-- The 1-edge simple path between `u` and `v` given `hadj : G.graph.Adj u v`. -/
def singleEdgePath {u v : V} (hadj : G.graph.Adj u v) : G.graph.Path u v :=
  SimpleGraph.Path.singleton hadj

@[simp]
lemma pathEdgeFinset_singleEdgePath {u v : V} (hadj : G.graph.Adj u v) :
    G.pathEdgeFinset (G.singleEdgePath hadj) = {s(u, v)} := by
  simp [pathEdgeFinset, singleEdgePath]

/-- Exact payment when player `i` unilaterally deviates to a direct edge
`hadj : G.graph.Adj (src i) (dst i)`. -/
lemma playerCost_update_singleEdge (σ : G.Profile) (i : Player)
    (hadj : G.graph.Adj (G.src i) (G.dst i)) :
    G.playerCost (Function.update σ i (G.singleEdgePath hadj)) i =
      G.cost s(G.src i, G.dst i) / ((G.edgeLoadOther σ i s(G.src i, G.dst i) : ℝ) + 1) := by
  unfold playerCost
  set p' := G.singleEdgePath hadj
  set σ' := Function.update σ i p'
  have hσ'i : σ' i = p' := Function.update_self i p' σ
  rw [hσ'i, G.pathEdgeFinset_singleEdgePath hadj, sum_singleton]
  have hload := G.edgeLoad_eq_edgeLoadOther_add σ' i s(G.src i, G.dst i)
  rw [G.edgeLoadOther_update σ i p', hσ'i, G.pathEdgeFinset_singleEdgePath hadj] at hload
  simp only [mem_singleton, ↓reduceIte] at hload
  rw [hload]
  push_cast
  rfl

lemma playerCost_update_singleEdge_le_cost (σ : G.Profile) (i : Player)
    (hadj : G.graph.Adj (G.src i) (G.dst i)) :
    G.playerCost (Function.update σ i (G.singleEdgePath hadj)) i ≤
      G.cost s(G.src i, G.dst i) := by
  rw [G.playerCost_update_singleEdge σ i hadj]
  exact div_le_self (G.cost_nonneg _)
    (by linarith [Nat.cast_nonneg (α := ℝ) (G.edgeLoadOther σ i s(G.src i, G.dst i))])

lemma playerCost_update_singleEdge_of_notMem (σ : G.Profile) (i : Player)
    (hadj : G.graph.Adj (G.src i) (G.dst i))
    (hnot : s(G.src i, G.dst i) ∉ G.pathEdgeFinset (σ i)) :
    G.playerCost (Function.update σ i (G.singleEdgePath hadj)) i =
      G.cost s(G.src i, G.dst i) / ((G.edgeLoad σ s(G.src i, G.dst i) : ℝ) + 1) := by
  rw [G.playerCost_update_singleEdge σ i hadj]
  have hload := G.edgeLoad_eq_edgeLoadOther_add σ i s(G.src i, G.dst i)
  simp only [hnot, ↓reduceIte, add_zero] at hload
  rw [hload]

/-- If a player `i` deviates to a path `p'` whose edges are contained in `(E_i \ A_i) ∪ A_j`
with `A_i ⊆ E_i` and `Disjoint E_i A_j`, the pure Nash inequality yields
`∑_{e ∈ A_i} cost(e) / load(e) ≤ ∑_{e ∈ A_j} cost(e) / (load(e) + 1)`. -/
private lemma nash_symmDiff_cost_bound {σ : G.Profile} (hNash : G.IsPureNash σ)
    (i : Player) (p' : G.graph.Path (G.src i) (G.dst i))
    {A_i A_j : Finset (Sym2 V)}
    (hAi_sub : A_i ⊆ G.pathEdgeFinset (σ i))
    (hdisj : Disjoint (G.pathEdgeFinset (σ i)) A_j)
    (hp'_sub : G.pathEdgeFinset p' ⊆ (G.pathEdgeFinset (σ i) \ A_i) ∪ A_j) :
    ∑ e ∈ A_i, G.cost e / (G.edgeLoad σ e : ℝ) ≤
      ∑ e ∈ A_j, G.cost e / ((G.edgeLoad σ e : ℝ) + 1) := by
  let E_i := G.pathEdgeFinset (σ i)
  let σ' := Function.update σ i p'
  have hσ'i : σ' i = p' := Function.update_self i p' σ
  have hle : G.playerCost σ i ≤ G.playerCost σ' i := hNash i p'
  unfold playerCost at hle
  rw [hσ'i] at hle
  have hdisj_split : Disjoint (E_i \ A_i) A_j := hdisj.mono_left sdiff_le
  have hp'_eq :
      G.pathEdgeFinset p' =
        (G.pathEdgeFinset p' ∩ (E_i \ A_i)) ∪ (G.pathEdgeFinset p' ∩ A_j) := by
    rw [← inter_union_distrib_left, inter_eq_left.mpr hp'_sub]
  have hp'_disj :
      Disjoint (G.pathEdgeFinset p' ∩ (E_i \ A_i)) (G.pathEdgeFinset p' ∩ A_j) :=
    hdisj_split.mono inter_subset_right inter_subset_right
  rw [hp'_eq, sum_union hp'_disj] at hle
  have hP₁_eq :
      ∑ e ∈ G.pathEdgeFinset p' ∩ (E_i \ A_i), G.cost e / (G.edgeLoad σ' e : ℝ) =
        ∑ e ∈ G.pathEdgeFinset p' ∩ (E_i \ A_i), G.cost e / (G.edgeLoad σ e : ℝ) := by
    apply sum_congr rfl
    intro e he
    have he_p' : e ∈ G.pathEdgeFinset (σ' i) := by
      rw [hσ'i]; exact (mem_inter.mp he).1
    have he_σ : e ∈ G.pathEdgeFinset (σ i) := (mem_sdiff.mp (mem_inter.mp he).2).1
    have h1 := G.edgeLoad_eq_edgeLoadOther_add σ' i e
    have h2 := G.edgeLoad_eq_edgeLoadOther_add σ i e
    rw [G.edgeLoadOther_update σ i p' e] at h1
    simp only [he_p', he_σ, ↓reduceIte] at h1 h2
    rw [h1, h2]
  have hP₁_le :
      ∑ e ∈ G.pathEdgeFinset p' ∩ (E_i \ A_i), G.cost e / (G.edgeLoad σ e : ℝ) ≤
        ∑ e ∈ E_i \ A_i, G.cost e / (G.edgeLoad σ e : ℝ) := by
    apply sum_le_sum_of_subset_of_nonneg inter_subset_right
    intro e _ _
    exact div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _)
  have hP₂_eq :
      ∑ e ∈ G.pathEdgeFinset p' ∩ A_j, G.cost e / (G.edgeLoad σ' e : ℝ) =
        ∑ e ∈ G.pathEdgeFinset p' ∩ A_j, G.cost e / ((G.edgeLoad σ e : ℝ) + 1) := by
    apply sum_congr rfl
    intro e he
    have he_p' : e ∈ G.pathEdgeFinset (σ' i) := by
      rw [hσ'i]; exact (mem_inter.mp he).1
    have he_not_σ : e ∉ G.pathEdgeFinset (σ i) :=
      Finset.disjoint_right.mp hdisj (mem_inter.mp he).2
    have h1 := G.edgeLoad_eq_edgeLoadOther_add σ' i e
    have h2 := G.edgeLoad_eq_edgeLoadOther_add σ i e
    rw [G.edgeLoadOther_update σ i p' e] at h1
    simp only [he_p', he_not_σ, ↓reduceIte, add_zero] at h1 h2
    rw [h1, ← h2]
    push_cast
    rfl
  have hP₂_le :
      ∑ e ∈ G.pathEdgeFinset p' ∩ A_j, G.cost e / ((G.edgeLoad σ e : ℝ) + 1) ≤
        ∑ e ∈ A_j, G.cost e / ((G.edgeLoad σ e : ℝ) + 1) := by
    apply sum_le_sum_of_subset_of_nonneg inter_subset_right
    intro e _ _
    exact div_nonneg (G.cost_nonneg e) (by positivity)
  have hEi_split :
      ∑ e ∈ E_i, G.cost e / (G.edgeLoad σ e : ℝ) =
        (∑ e ∈ E_i \ A_i, G.cost e / (G.edgeLoad σ e : ℝ)) +
          ∑ e ∈ A_i, G.cost e / (G.edgeLoad σ e : ℝ) := by
    rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset hAi_sub]
  rw [hEi_split, hP₁_eq, hP₂_eq] at hle
  linarith

/-- **Pairwise Acyclicity Theorem (Properness of Pure Nash Equilibria)**:
If all edges of `G.graph` have strictly positive cost, then in every pure Nash equilibrium `σ`,
for any two players `i, j`, the union subgraph `fromEdgeSet ↑(E(σ_i) ∪ E(σ_j))` is acyclic. -/
theorem nash_pair_isAcyclic
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {σ : G.Profile} (hNash : G.IsPureNash σ) (i j : Player) :
    (SimpleGraph.fromEdgeSet
      (((G.pathEdgeFinset (σ i) ∪ G.pathEdgeFinset (σ j) : Finset (Sym2 V)) :
        Set (Sym2 V)))).IsAcyclic := by
  classical
  let E_i := G.pathEdgeFinset (σ i)
  let E_j := G.pathEdgeFinset (σ j)
  let H := SimpleGraph.fromEdgeSet (((E_i ∪ E_j : Finset (Sym2 V)) : Set (Sym2 V)))
  have hH_le : H ≤ G.graph := by
    intro u w hadj
    rw [fromEdgeSet_adj] at hadj
    rcases Finset.mem_coe.mp hadj.1 |> mem_union.mp with h1 | h2
    · exact (G.graph.mem_edgeSet).mp
        (Walk.edges_subset_edgeSet (σ i).1 ((G.mem_pathEdgeFinset _ _).mp h1))
    · exact (G.graph.mem_edgeSet).mp
        (Walk.edges_subset_edgeSet (σ j).1 ((G.mem_pathEdgeFinset _ _).mp h2))
  intro v₀ C hC
  let E_C : Finset (Sym2 V) := C.edges.toFinset
  have hEC_sub : E_C ⊆ E_i ∪ E_j := by
    intro e he
    have heH : e ∈ H.edgeSet := Walk.edges_subset_edgeSet C (List.mem_toFinset.mp he)
    rw [edgeSet_fromEdgeSet] at heH
    exact heH.1
  have hnot_sub_single : ∀ k : Player, ¬ (E_C ⊆ G.pathEdgeFinset (σ k)) := by
    intro k hsub
    let Hk := SimpleGraph.fromEdgeSet ((G.pathEdgeFinset (σ k) : Set (Sym2 V)))
    have hpath_acyc :
        ∀ {a b : V} (p : G.graph.Walk a b), p.IsPath →
          (SimpleGraph.fromEdgeSet ((p.edges.toFinset : Set (Sym2 V)))).IsAcyclic := by
      intro a b p hp
      induction p with
      | nil =>
        simp [fromEdgeSet_empty, isAcyclic_bot]
      | @cons u w b hadj rest ih =>
        have hnodup := List.nodup_cons.mp hp.support_nodup
        have hu_not_sup : u ∉ rest.support := hnodup.1
        have hrest_path : rest.IsPath := Walk.IsPath.mk' hnodup.2
        have ih_rest := ih hrest_path
        let Hr := SimpleGraph.fromEdgeSet ((rest.edges.toFinset : Set (Sym2 V)))
        have hnot_reach : ¬ Hr.Reachable u w := by
          intro hr
          obtain ⟨q, hq⟩ := hr.exists_isPath
          cases q with
          | nil => exact hadj.ne rfl
          | @cons _ z _ hadj_uz _ =>
            rw [fromEdgeSet_adj] at hadj_uz
            have he_rest : s(u, z) ∈ rest.edges := List.mem_toFinset.mp hadj_uz.1
            exact hu_not_sup (Walk.fst_mem_support_of_mem_edges rest he_rest)
        have hsup_eq :
            SimpleGraph.fromEdgeSet (((Walk.cons hadj rest).edges.toFinset : Set (Sym2 V))) =
              Hr ⊔ SimpleGraph.fromEdgeSet {s(u, w)} := by
          ext x y
          simp only [Hr, sup_adj, fromEdgeSet_adj, Walk.edges_cons, List.toFinset_cons,
            coe_insert, Set.mem_insert_iff, Set.mem_singleton_iff, mem_coe, List.mem_toFinset]
          tauto
        rw [hsup_eq]
        exact ih_rest.sup_edge_of_not_reachable hnot_reach
    have hHk_acyc : Hk.IsAcyclic := hpath_acyc (σ k).1 (σ k).2
    have hC_Hk : ∀ e ∈ C.edges, e ∈ Hk.edgeSet := by
      intro e he
      have he_k : e ∈ G.pathEdgeFinset (σ k) := hsub (List.mem_toFinset.mpr he)
      have he_G : e ∈ G.graph.edgeSet :=
        Walk.edges_subset_edgeSet (σ k).1 ((G.mem_pathEdgeFinset _ _).mp he_k)
      rw [edgeSet_fromEdgeSet]
      exact ⟨he_k, G.graph.not_isDiag_of_mem_edgeSet he_G⟩
    exact hHk_acyc (C.transfer Hk hC_Hk) (hC.transfer hC_Hk)
  let A_j : Finset (Sym2 V) := E_C \ E_i
  let A_i : Finset (Sym2 V) := E_C \ E_j
  have hAj_nonempty : A_j.Nonempty := sdiff_nonempty.mpr (hnot_sub_single i)
  have hAi_nonempty : A_i.Nonempty := sdiff_nonempty.mpr (hnot_sub_single j)
  have hAj_sub_Ej : A_j ⊆ E_j := by
    intro e he
    rcases mem_sdiff.mp he with ⟨heC, hnotEi⟩
    exact (mem_union.mp (hEC_sub heC)).resolve_left hnotEi
  have hAi_sub_Ei : A_i ⊆ E_i := by
    intro e he
    rcases mem_sdiff.mp he with ⟨heC, hnotEj⟩
    exact (mem_union.mp (hEC_sub heC)).resolve_right hnotEj
  have hwalk_ne : ∀ {a b : V} (w : G.graph.Walk a b), w.IsPath → w.edges ≠ [] → a ≠ b := by
    intro a b w hp hne h_eq
    subst h_eq
    cases w with
    | nil => exact hne rfl
    | cons _ rest =>
      exact (List.nodup_cons.mp hp.support_nodup).1 (Walk.end_mem_support rest)
  have hsrc_ne : ∀ k : Player, (G.pathEdgeFinset (σ k)).Nonempty → G.src k ≠ G.dst k := by
    intro k hne
    apply hwalk_ne (σ k).1 (σ k).2
    intro hempty
    simp [pathEdgeFinset, hempty] at hne
  have hsi_ne : G.src i ≠ G.dst i := hsrc_ne i (hAi_nonempty.mono hAi_sub_Ei)
  have hsj_ne : G.src j ≠ G.dst j := hsrc_ne j (hAj_nonempty.mono hAj_sub_Ej)
  have hEC_even : ∀ x : V, ¬ Odd (edgeSetDeg E_C x) := by
    intro x
    rw [odd_edgeSetDeg_trail C hC.isTrail x]
    simp
  have hex_dev :
      ∀ (k : Player) (F : Finset (Sym2 V)), G.src k ≠ G.dst k →
        ∃ p' : G.graph.Path (G.src k) (G.dst k),
          G.pathEdgeFinset p' ⊆
            (G.pathEdgeFinset (σ k) \ (E_C \ F)) ∪ (E_C \ G.pathEdgeFinset (σ k)) := by
    intro k F hsk
    let E_k := G.pathEdgeFinset (σ k)
    have hodd_k :
        ∀ x : V, Odd (edgeSetDeg (symmDiff E_k E_C) x) ↔ (x = G.src k ∨ x = G.dst k) := by
      intro x
      rw [odd_edgeSetDeg_symmDiff_of_even hEC_even x]
      dsimp only [E_k, pathEdgeFinset]
      rw [odd_edgeSetDeg_trail (σ k).1 (σ k).2.isTrail x]
      constructor
      · intro hiff
        by_cases hx : x = G.src k
        · exact Or.inl hx
        · by_cases hxd : x = G.dst k
          · exact Or.inr hxd
          · exact absurd (hiff.mpr hxd) hx
      · rintro (rfl | rfl)
        · exact ⟨fun _ ↦ hsk, fun _ ↦ rfl⟩
        · exact ⟨fun h ↦ absurd h.symm hsk, fun h ↦ absurd rfl h⟩
    have hreach := reachable_of_unique_odd_pair hodd_k
    obtain ⟨pk, hpk⟩ := hreach.exists_isPath
    have hK_le :
        SimpleGraph.fromEdgeSet (((symmDiff E_k E_C : Finset (Sym2 V)) : Set (Sym2 V))) ≤
          G.graph := by
      intro u w hadj
      rw [fromEdgeSet_adj] at hadj
      rcases mem_symmDiff.mp (Finset.mem_coe.mp hadj.1) with ⟨hk, _⟩ | ⟨hc, _⟩
      · exact (G.graph.mem_edgeSet).mp
          (Walk.edges_subset_edgeSet (σ k).1 ((G.mem_pathEdgeFinset _ _).mp hk))
      · have heH := Walk.edges_subset_edgeSet C (List.mem_toFinset.mp hc)
        exact hH_le ((H.mem_edgeSet).mp heH)
    let p' : G.graph.Path (G.src k) (G.dst k) := ⟨pk.mapLe hK_le, hpk.mapLe hK_le⟩
    refine ⟨p', fun e he ↦ ?_⟩
    have he_pk : e ∈ pk.edges := by
      have : e ∈ (pk.mapLe hK_le).edges := (G.mem_pathEdgeFinset p' e).mp he
      simpa using this
    have he_sd : e ∈ symmDiff E_k E_C :=
      (edgeSet_fromEdgeSet _ ▸ Walk.edges_subset_edgeSet pk he_pk).1
    rcases mem_symmDiff.mp he_sd with ⟨hek, hnotC⟩ | ⟨heC, hnotk⟩
    · apply mem_union_left
      rw [mem_sdiff]
      exact ⟨hek, fun h ↦ hnotC (mem_sdiff.mp h).1⟩
    · apply mem_union_right
      exact mem_sdiff.mpr ⟨heC, hnotk⟩
  obtain ⟨pi', hpi'_sub⟩ := hex_dev i E_j hsi_ne
  have hij_bound :=
    G.nash_symmDiff_cost_bound hNash i pi' hAi_sub_Ei disjoint_sdiff_self_right hpi'_sub
  obtain ⟨pj', hpj'_sub⟩ := hex_dev j E_i hsj_ne
  have hji_bound :=
    G.nash_symmDiff_cost_bound hNash j pj' hAj_sub_Ej disjoint_sdiff_self_right hpj'_sub
  have hAj_strict :
      ∑ e ∈ A_j, G.cost e / ((G.edgeLoad σ e : ℝ) + 1) <
        ∑ e ∈ A_j, G.cost e / (G.edgeLoad σ e : ℝ) := by
    apply sum_lt_sum
    · intro e he
      have hm_pos : (0 : ℝ) < (G.edgeLoad σ e : ℝ) :=
        Nat.cast_pos.mpr (G.edgeLoad_pos_of_mem (hAj_sub_Ej he))
      exact div_le_div_of_nonneg_left (G.cost_nonneg e) hm_pos (by linarith)
    · obtain ⟨e₀, he₀⟩ := hAj_nonempty
      refine ⟨e₀, he₀, ?_⟩
      have hm_pos : (0 : ℝ) < (G.edgeLoad σ e₀ : ℝ) :=
        Nat.cast_pos.mpr (G.edgeLoad_pos_of_mem (hAj_sub_Ej he₀))
      have hc_pos : 0 < G.cost e₀ :=
        hpos e₀
          (Walk.edges_subset_edgeSet (σ j).1 ((G.mem_pathEdgeFinset _ _).mp (hAj_sub_Ej he₀)))
      exact div_lt_div_of_pos_left hc_pos hm_pos (by linarith)
  have hAi_strict :
      ∑ e ∈ A_i, G.cost e / ((G.edgeLoad σ e : ℝ) + 1) <
        ∑ e ∈ A_i, G.cost e / (G.edgeLoad σ e : ℝ) := by
    apply sum_lt_sum
    · intro e he
      have hm_pos : (0 : ℝ) < (G.edgeLoad σ e : ℝ) :=
        Nat.cast_pos.mpr (G.edgeLoad_pos_of_mem (hAi_sub_Ei he))
      exact div_le_div_of_nonneg_left (G.cost_nonneg e) hm_pos (by linarith)
    · obtain ⟨e₀, he₀⟩ := hAi_nonempty
      refine ⟨e₀, he₀, ?_⟩
      have hm_pos : (0 : ℝ) < (G.edgeLoad σ e₀ : ℝ) :=
        Nat.cast_pos.mpr (G.edgeLoad_pos_of_mem (hAi_sub_Ei he₀))
      have hc_pos : 0 < G.cost e₀ :=
        hpos e₀
          (Walk.edges_subset_edgeSet (σ i).1 ((G.mem_pathEdgeFinset _ _).mp (hAi_sub_Ei he₀)))
      exact div_lt_div_of_pos_left hc_pos hm_pos (by linarith)
  linarith

/-- Sub-path Uniqueness Corollary: in any pure Nash equilibrium with positive edge costs, if
`Q₁, Q₂ : G.graph.Path u v` use only edges of `σ i` and `σ j` respectively (for instance, sub-paths
of `σ i` and `σ j` between two common vertices `u` and `v`), then `Q₁ = Q₂`. -/
theorem nash_subpath_eq
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {σ : G.Profile} (hNash : G.IsPureNash σ) {i j : Player} {u v : V}
    (Q₁ Q₂ : G.graph.Path u v)
    (hQ₁ : G.pathEdgeFinset Q₁ ⊆ G.pathEdgeFinset (σ i) ∪ G.pathEdgeFinset (σ j))
    (hQ₂ : G.pathEdgeFinset Q₂ ⊆ G.pathEdgeFinset (σ i) ∪ G.pathEdgeFinset (σ j)) :
    Q₁ = Q₂ := by
  let U := G.pathEdgeFinset (σ i) ∪ G.pathEdgeFinset (σ j)
  let H := SimpleGraph.fromEdgeSet ((U : Set (Sym2 V)))
  have hAcyc : H.IsAcyclic := G.nash_pair_isAcyclic hpos hNash i j
  have htr₁ : ∀ e ∈ Q₁.1.edges, e ∈ H.edgeSet := by
    intro e he
    rw [edgeSet_fromEdgeSet]
    exact ⟨hQ₁ (List.mem_toFinset.mpr he),
      G.graph.not_isDiag_of_mem_edgeSet (Walk.edges_subset_edgeSet Q₁.1 he)⟩
  have htr₂ : ∀ e ∈ Q₂.1.edges, e ∈ H.edgeSet := by
    intro e he
    rw [edgeSet_fromEdgeSet]
    exact ⟨hQ₂ (List.mem_toFinset.mpr he),
      G.graph.not_isDiag_of_mem_edgeSet (Walk.edges_subset_edgeSet Q₂.1 he)⟩
  let P₁ : H.Path u v := ⟨Q₁.1.transfer H htr₁, Q₁.2.transfer htr₁⟩
  let P₂ : H.Path u v := ⟨Q₂.1.transfer H htr₂, Q₂.2.transfer htr₂⟩
  have heq : P₁ = P₂ := @Subsingleton.elim _ (hAcyc.subsingleton_path u v) P₁ P₂
  have hH_le : H ≤ G.graph := by
    intro x y hadj
    rw [fromEdgeSet_adj] at hadj
    rcases mem_union.mp (Finset.mem_coe.mp hadj.1) with h1 | h2
    · exact (G.graph.mem_edgeSet).mp
        (Walk.edges_subset_edgeSet (σ i).1 ((G.mem_pathEdgeFinset _ _).mp h1))
    · exact (G.graph.mem_edgeSet).mp
        (Walk.edges_subset_edgeSet (σ j).1 ((G.mem_pathEdgeFinset _ _).mp h2))
  have hmap_tr : ∀ {a b : V} (w : G.graph.Walk a b) (htr : ∀ e ∈ w.edges, e ∈ H.edgeSet),
      (w.transfer H htr).mapLe hH_le = w := by
    intro a b w htr
    induction w with
    | nil => rfl
    | cons _ _ ih =>
      dsimp only [Walk.transfer, Walk.mapLe, Walk.map]
      exact congrArg _ (ih _)
  have hw₁ : P₁.1.mapLe hH_le = Q₁.1 := hmap_tr Q₁.1 htr₁
  have hw₂ : P₂.1.mapLe hH_le = Q₂.1 := hmap_tr Q₂.1 htr₂
  apply Subtype.ext
  rw [← hw₁, ← hw₂, heq]

end ShapleyNetworkGame


/-! # Part 2: the gadget and its finite certificate -/

/-! ## The certified 5-chord gadget (`p = 5`, `m = 9`) -/

def edgeSrc (e : Nat) : Nat := if e < 9 then e else [0, 1, 2, 4, 6].getD (e - 9) 0
def edgeDst (e : Nat) : Nat := if e < 9 then e + 1 else [3, 5, 7, 8, 9].getD (e - 9) 0

/-- Macro-edge index `0..13` joining vertices `u, v` of the gadget: `0..8` are the floor segments
`(e, e+1)`, `9..13` are the chords `(0,3), (1,5), (2,7), (4,8), (6,9)`. -/
def edgeOfVerts (u v : Nat) : Option Nat :=
  (List.range 14).find? fun e =>
    (u == edgeSrc e && v == edgeDst e) || (v == edgeSrc e && u == edgeDst e)

/-- Source vertex of chord `r`: `0, 1, 2, 4, 6`. -/
def chordS (r : Fin 5) : Fin 10 := ![0, 1, 2, 4, 6] r

/-- Target vertex of chord `r`: `3, 5, 7, 8, 9`. -/
def chordT (r : Fin 5) : Fin 10 := ![3, 5, 7, 8, 9] r

lemma edgeOfVerts_cases {u v e : Nat} (h : edgeOfVerts u v = some e) :
    e < 14 ∧ ((u = edgeSrc e ∧ v = edgeDst e) ∨ (v = edgeSrc e ∧ u = edgeDst e)) := by
  unfold edgeOfVerts at h
  refine ⟨List.mem_range.mp (List.mem_of_find?_eq_some h), ?_⟩
  have hp := List.find?_some h
  simpa only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using hp

lemma edgeOfVerts_lt {u v e : Nat} (h : edgeOfVerts u v = some e) : e < 14 :=
  (edgeOfVerts_cases h).1

lemma edgeOfVerts_endpoints_eq {u₁ v₁ u₂ v₂ e : Nat}
    (h1 : edgeOfVerts u₁ v₁ = some e) (h2 : edgeOfVerts u₂ v₂ = some e) :
    u₁ = u₂ ∨ u₁ = v₂ := by
  rcases (edgeOfVerts_cases h1).2 with ⟨a, b⟩ | ⟨a, b⟩ <;>
    rcases (edgeOfVerts_cases h2).2 with ⟨c, d⟩ | ⟨c, d⟩ <;> omega
/-- Sequence of macro-edges traversed by a vertex path `vp : List Nat`. -/
def edgesOfVPath : List Nat → List Nat
  | u :: v :: rest =>
    match edgeOfVerts u v with
    | some e => e :: edgesOfVPath (v :: rest)
    | none => []
  | _ => []

lemma mem_edgesOfVPath_lt {vp : List Nat} {e : Nat} (he : e ∈ edgesOfVPath vp) : e < 14 := by
  induction vp with
  | nil => cases he
  | cons u tail ih =>
    cases tail with
    | nil => cases he
    | cons v rest =>
      dsimp only [edgesOfVPath] at he
      cases h_ev : edgeOfVerts u v with
      | none => simp [h_ev] at he
      | some e₀ =>
        simp only [h_ev, List.mem_cons] at he
        rcases he with rfl | he_rest
        · exact edgeOfVerts_lt h_ev
        · exact ih he_rest

private lemma mem_edgesOfVPath_endpoints {vp : List Nat} {e : Nat}
    (he : e ∈ edgesOfVPath vp) :
    ∃ x ∈ vp, ∃ y ∈ vp, edgeOfVerts x y = some e := by
  induction vp with
  | nil => cases he
  | cons u tail ih =>
    cases tail with
    | nil => cases he
    | cons v rest =>
      dsimp only [edgesOfVPath] at he
      cases h_ev : edgeOfVerts u v with
      | none => simp [h_ev] at he
      | some e₀ =>
        simp only [h_ev, List.mem_cons] at he
        rcases he with rfl | he_rest
        · exact ⟨u, List.mem_cons_self, v, List.mem_cons_of_mem _ List.mem_cons_self, h_ev⟩
        · obtain ⟨x, hx, y, hy, hxy⟩ := ih he_rest
          exact ⟨x, List.mem_cons_of_mem _ hx, y, List.mem_cons_of_mem _ hy, hxy⟩

lemma edgesOfVPath_nodup {vp : List Nat} (hnodup : vp.Nodup) : (edgesOfVPath vp).Nodup := by
  induction vp with
  | nil => simp [edgesOfVPath]
  | cons u tail ih =>
    cases tail with
    | nil => simp [edgesOfVPath]
    | cons v rest =>
      have hcons := List.nodup_cons.mp hnodup
      dsimp only [edgesOfVPath]
      cases h_ev : edgeOfVerts u v with
      | none => simp
      | some e₀ =>
        rw [List.nodup_cons]
        refine ⟨?_, ih hcons.2⟩
        intro hmem
        obtain ⟨x, hx, y, hy, hxy⟩ := mem_edgesOfVPath_endpoints hmem
        rcases edgeOfVerts_endpoints_eq h_ev hxy with rfl | rfl
        · exact hcons.1 hx
        · exact hcons.1 hy
/-- Predicate that `vp : List Nat` is a non-empty chain of gadget vertices `< 10` with valid
consecutive gadget edges. -/
def IsGadgetChain : List Nat → Prop
  | [] => False
  | [u] => u < 10
  | u :: v :: rest => u < 10 ∧ (edgeOfVerts u v).isSome ∧ IsGadgetChain (v :: rest)

lemma isGadgetChain_mem_lt {vp : List Nat} (hc : IsGadgetChain vp) {x : Nat} (hx : x ∈ vp) :
    x < 10 := by
  induction vp with
  | nil => cases hc
  | cons u tail ih =>
    cases tail with
    | nil =>
      simp only [List.mem_singleton] at hx
      subst hx
      exact hc
    | cons v rest =>
      rcases List.mem_cons.mp hx with rfl | hx_tail
      · exact hc.1
      · exact ih hc.2.2 hx_tail

/-- Fuel-bounded DFS generating all duplicate-free vertex paths from `cur` to `dst` in the
10-vertex gadget. -/
def genVPathsAux : Nat → Nat → Nat → List Nat → List (List Nat)
  | 0, cur, dst, _ => if cur == dst then [[cur]] else []
  | fuel + 1, cur, dst, vis =>
    if cur == dst then [[cur]]
    else
      (List.range 10).flatMap fun nxt =>
        if (edgeOfVerts cur nxt).isSome && !vis.contains nxt then
          (genVPathsAux fuel nxt dst (nxt :: vis)).map (fun p => cur :: p)
        else []

def genVPaths (s t : Nat) : List (List Nat) :=
  genVPathsAux 10 s t [s]

private lemma mem_genVPathsAux {fuel : Nat} {vp : List Nat} {cur dst : Nat} {vis : List Nat}
    (hc : IsGadgetChain vp) (hnodup : vp.Nodup)
    (hhead : vp.head? = some cur) (hlast : vp.getLast? = some dst)
    (hvis : ∀ z ∈ vp.tail, z ∉ vis) (hfuel : vp.length ≤ fuel + 1) :
    vp ∈ genVPathsAux fuel cur dst vis := by
  induction fuel generalizing vp cur vis with
  | zero =>
    cases vp with
    | nil => simp at hhead
    | cons u tail =>
      cases tail with
      | nil =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hhead; subst hlast
        simp [genVPathsAux]
      | cons v rest =>
        simp at hfuel
  | succ fuel ih =>
    cases vp with
    | nil => simp at hhead
    | cons u tail =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases tail with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        simp [genVPathsAux]
      | cons nxt rest =>
        have hnodup_u := List.nodup_cons.mp hnodup
        have hu_ne_dst : u ≠ dst := by
          intro h_eq
          subst h_eq
          have hne_nr : nxt :: rest ≠ [] := List.cons_ne_nil _ _
          have hlast_mem : (nxt :: rest).getLast hne_nr ∈ nxt :: rest := List.getLast_mem hne_nr
          have hlast_eq : (nxt :: rest).getLast hne_nr = u := by
            have hgl : (u :: nxt :: rest).getLast? = some ((nxt :: rest).getLast hne_nr) := by
              rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hne_nr]
            rw [hgl, Option.some.injEq] at hlast
            exact hlast
          rw [hlast_eq] at hlast_mem
          exact hnodup_u.1 hlast_mem
        dsimp only [genVPathsAux]
        have hbeq : (u == dst) = false := beq_false_of_ne hu_ne_dst
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [List.mem_flatMap]
        have hnxt_lt : nxt < 10 := isGadgetChain_mem_lt hc.2.2 List.mem_cons_self
        refine ⟨nxt, List.mem_range.mpr hnxt_lt, ?_⟩
        have hnxt_not_vis : nxt ∉ vis := hvis nxt List.mem_cons_self
        have hcond : ((edgeOfVerts u nxt).isSome && !vis.contains nxt) = true := by
          simp [hc.2.1, hnxt_not_vis]
        simp only [hcond, ↓reduceIte, List.mem_map]
        refine ⟨nxt :: rest, ih hc.2.2 hnodup_u.2 rfl ?_ ?_ ?_, rfl⟩
        · simpa using hlast
        · intro z hz hmem
          have hnodup_nxt := List.nodup_cons.mp hnodup_u.2
          rcases List.mem_cons.mp hmem with rfl | h_in_vis
          · exact hnodup_nxt.1 hz
          · exact hvis z (List.mem_cons_of_mem _ hz) h_in_vis
        · simp only [List.length_cons] at hfuel ⊢
          omega

/-- Completeness of `genVPaths`: every duplicate-free gadget vertex chain from `s` to `t` appears
in `genVPaths s t`. -/
theorem mem_genVPaths {vp : List Nat} {s t : Nat}
    (hc : IsGadgetChain vp) (hnodup : vp.Nodup)
    (hhead : vp.head? = some s) (hlast : vp.getLast? = some t) :
    vp ∈ genVPaths s t := by
  have hlen : vp.length ≤ 10 := by
    have hsub : vp.toFinset ⊆ Finset.range 10 := by
      intro x hx
      exact Finset.mem_range.mpr (isGadgetChain_mem_lt hc (List.mem_toFinset.mp hx))
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnodup, Finset.card_range] at hcard
    exact hcard
  have hvis : ∀ z ∈ vp.tail, z ∉ [s] := by
    cases vp with
    | nil => simp
    | cons u tail =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      intro z hz hmem
      simp only [List.mem_singleton] at hmem
      subst hmem
      exact (List.nodup_cons.mp hnodup).1 hz
  exact mem_genVPathsAux hc hnodup hhead hlast hvis (by omega)
/-- Prefix of a list up to and including the first occurrence of `target`. -/
def takeTo {α : Type*} [BEq α] (target : α) : List α → List α
  | [] => []
  | x :: xs => if x == target then [x] else x :: takeTo target xs

/-- Oriented sub-list between `u` and `w` (ordered from `u` to `w`). -/
def betweenList {α : Type*} [BEq α] (u w : α) : List α → List α
  | [] => []
  | x :: xs =>
    if x == u then takeTo w (x :: xs)
    else if x == w then (takeTo u (x :: xs)).reverse
    else betweenList u w xs

lemma takeTo_filterMap {α : Type*} [DecidableEq α] (f : α → Option Nat)
    {y : α} {w : Nat}
    (hfy : f y = some w) (hinj : ∀ z : α, f z = some w → z = y) (L : List α) :
    (takeTo y L).filterMap f = takeTo w (L.filterMap f) := by
  induction L with
  | nil => rfl
  | cons z zs ih =>
    by_cases hzy : z = y
    · subst hzy
      simp [takeTo, hfy]
    · have hbeq : (z == y) = false := beq_false_of_ne hzy
      dsimp only [takeTo]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      cases hfz : f z with
      | none =>
        simp [List.filterMap, hfz, ih]
      | some c =>
        have hcw : c ≠ w := fun h ↦ hzy (hinj z (h ▸ hfz))
        have hbeq_c : (c == w) = false := beq_false_of_ne hcw
        simp [List.filterMap, hfz, takeTo, hbeq_c, ih]

lemma betweenList_filterMap {α : Type*} [DecidableEq α] (f : α → Option Nat)
    {x y : α} {u w : Nat}
    (hfx : f x = some u) (hfy : f y = some w)
    (hinj_u : ∀ z : α, f z = some u → z = x)
    (hinj_w : ∀ z : α, f z = some w → z = y)
    (L : List α) :
    (betweenList x y L).filterMap f = betweenList u w (L.filterMap f) := by
  induction L with
  | nil => rfl
  | cons z zs ih =>
    by_cases hzx : z = x
    · subst hzx
      have hstep := takeTo_filterMap f hfy hinj_w (z :: zs)
      simpa [betweenList, List.filterMap, hfx] using hstep
    · have hbeq_x : (z == x) = false := beq_false_of_ne hzx
      by_cases hzy : z = y
      · subst hzy
        have hwu : w ≠ u := fun h ↦ hzx (hinj_u z (h ▸ hfy))
        have hbeq_wu : (w == u) = false := beq_false_of_ne hwu
        have hstep := congrArg List.reverse (takeTo_filterMap f hfx hinj_u (z :: zs))
        simpa [betweenList, List.filterMap, hbeq_x, hfy, hbeq_wu] using hstep
      · have hbeq_y : (z == y) = false := beq_false_of_ne hzy
        dsimp only [betweenList]
        simp only [hbeq_x, hbeq_y, Bool.false_eq_true, ↓reduceIte]
        cases hfz : f z with
        | none =>
          simp [List.filterMap, hfz, ih]
        | some c =>
          have hcu : (c == u) = false := beq_false_of_ne fun h ↦ hzx (hinj_u z (h ▸ hfz))
          have hcw : (c == w) = false := beq_false_of_ne fun h ↦ hzy (hinj_w z (h ▸ hfz))
          simp [List.filterMap, hfz, betweenList, hcu, hcw, ih]

/-- Pairwise sub-path agreement check on two gadget vertex paths. -/
def vpathProper (vp1 vp2 : List Nat) : Bool :=
  vp1.all fun u =>
    if !vp2.contains u then true
    else vp2.all fun w =>
      if u < w && vp1.contains w then
        betweenList u w vp1 == betweenList u w vp2
      else true

lemma vpathProper_of_betweenList_eq {vp1 vp2 : List Nat}
    (h : ∀ u ∈ vp1, ∀ w ∈ vp2, u ∈ vp2 → w ∈ vp1 → betweenList u w vp1 = betweenList u w vp2) :
    vpathProper vp1 vp2 = true := by
  unfold vpathProper
  rw [List.all_eq_true]
  intro u hu1
  by_cases hu2 : vp2.contains u = true
  · simp only [hu2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true]
    intro w hw2
    split_ifs with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hu2 hcond
      rw [beq_iff_eq]
      exact h u hu1 w hw2 hu2 hcond.2
    · rfl
  · have hu_not : u ∉ vp2 := fun hm ↦ hu2 (List.contains_iff_mem.mpr hm)
    simp [hu_not]

/-- Numerators of the LP-optimal boundary vector `x₀` over the denominator `4,545,338,014`
(floor edges `0..8`, then chord edges `9..13`). -/
def x0Num : List Nat :=
  [391520790, 540069408, 639521580, 481208376, 443838400, 458977548, 586432220, 593933800,
   409835892, 630290856, 677219739, 727805448, 844863314, 795100956]

/-- Numerator of `α₀ = 1,114,793,237 / 4,545,338,014`. -/
def a0Num : Nat := 1114793237

/-- Numerators of the strict interior witness `x₁` over the denominator `10,000`. -/
def x1Num : List Nat :=
  [861, 1188, 1404, 1064, 972, 1015, 1285, 1306, 905, 1382, 1485, 1596, 1854, 1744]

/-- Numerator of `α₁ = 2448 / 10000 = 153 / 625`. -/
def a1Num : Nat := 2448

/-- Load of macro-edge `e`: the floor player (edges `0..8`), the chord players whose path contains
`e`, and `h` external players if the common external path contains `e`. -/
def edgeLoadIn (eprof : List (List Nat)) (pext : List Nat) (h : Nat) (e : Nat) : Nat :=
  (if e < 9 then 1 else 0) +
  (eprof.filter fun p => p.contains e).length +
  (if pext.contains e then h else 0)

/-- `2520`-cleared integer path cost (`2520 = lcm(1, …, 9)`). -/
def pathScaledSum (nums : List Nat) (eprof : List (List Nat)) (pext : List Nat) (h : Nat)
    (p : List Nat) : Nat :=
  (p.map fun e => nums.getD e 0 * (2520 / edgeLoadIn eprof pext h e)).sum

/-- Chord player `r` does not use chord `9 + r` and gains by switching to it: weakly at `x₀`,
strictly at `x₁`. -/
def devWitness (eprof : List (List Nat)) (pext : List Nat) (h : Nat) (r : Nat) : Bool :=
  let pr := eprof.getD r []
  if pr.contains (9 + r) then false
  else
    decide (pathScaledSum x0Num eprof pext h pr ≥
      x0Num.getD (9 + r) 0 * (2520 / (edgeLoadIn eprof pext h (9 + r) + 1))) &&
    decide (pathScaledSum x1Num eprof pext h pr >
      x1Num.getD (9 + r) 0 * (2520 / (edgeLoadIn eprof pext h (9 + r) + 1)))

/-- External-path cost `h · cost(ex)` is at least `α` at `x₀` and more than `α` at `x₁`. -/
def extOk (eprof : List (List Nat)) (ex : List Nat) (h : Nat) : Bool :=
  decide (h * pathScaledSum x0Num eprof ex h ex ≥ 2520 * a0Num) &&
  decide (h * pathScaledSum x1Num eprof ex h ex > 2520 * a1Num)

/-- The vertex paths of chord player `r`. -/
def chordPaths (r : Fin 5) : List (List Nat) := genVPaths (chordS r).1 (chordT r).1

/-- The pairwise-proper chord profiles. -/
def properProfiles : List (List (List Nat)) :=
  (chordPaths 0).flatMap fun p0 =>
    ((chordPaths 1).filter (vpathProper p0)).flatMap fun p1 =>
      ((chordPaths 2).filter fun p2 => vpathProper p0 p2 && vpathProper p1 p2).flatMap fun p2 =>
        ((chordPaths 3).filter fun p3 =>
          vpathProper p0 p3 && vpathProper p1 p3 && vpathProper p2 p3).flatMap fun p3 =>
          ((chordPaths 4).filter fun p4 => vpathProper p0 p4 && vpathProper p1 p4 &&
            vpathProper p2 p4 && vpathProper p3 p4).map fun p4 => [p0, p1, p2, p3, p4]

/-- External paths proper with every chord path of the profile. -/
def properExt (prof : List (List Nat)) : List (List Nat) :=
  (genVPaths 0 9).filter fun vex => prof.all (vpathProper vex)

/-- Check of one chord profile: `h = 0`, `h = 1, 2`, and `h = 3` (external cost alone). -/
def checkProfile (prof : List (List Nat)) : Bool :=
  let eprof := prof.map edgesOfVPath
  (eprof == [[9], [10], [11], [12], [13]] || (List.range 5).any (devWitness eprof [] 0)) &&
  ((properExt prof).all fun vex =>
    let ex := edgesOfVPath vex
    ([1, 2].all fun h => extOk eprof ex h || (List.range 5).any (devWitness eprof ex h)) &&
    extOk eprof ex 3)

/-- The check restricted to the `i`-th pair (path of chord 0, path of chord 1). -/
def checkFrom (p0 : List Nat) : Bool :=
  (((chordPaths 1).filter (vpathProper p0)).all fun p1 =>
    ((chordPaths 2).filter fun p2 => vpathProper p0 p2 && vpathProper p1 p2).all fun p2 =>
      ((chordPaths 3).filter fun p3 =>
        vpathProper p0 p3 && vpathProper p1 p3 && vpathProper p2 p3).all fun p3 =>
        ((chordPaths 4).filter fun p4 => vpathProper p0 p4 && vpathProper p1 p4 &&
          vpathProper p2 p4 && vpathProper p3 p4).all fun p4 =>
          checkProfile [p0, p1, p2, p3, p4])

def checkIdx (i : Nat) : Bool := (chordPaths 0)[i]?.all checkFrom

/-! ### Counts stated in the package -/

theorem count_chordPaths :
    (List.finRange 5).map (fun r => (chordPaths r).length) = [13, 15, 17, 15, 13] := by
  decide +kernel

theorem count_extPaths : (genVPaths 0 9).length = 30 := by decide +kernel

theorem checkIdx_0 : checkIdx 0 = true := by decide +kernel
theorem checkIdx_1 : checkIdx 1 = true := by decide +kernel
theorem checkIdx_2 : checkIdx 2 = true := by decide +kernel
theorem checkIdx_3 : checkIdx 3 = true := by decide +kernel
theorem checkIdx_4 : checkIdx 4 = true := by decide +kernel
theorem checkIdx_5 : checkIdx 5 = true := by decide +kernel
theorem checkIdx_6 : checkIdx 6 = true := by decide +kernel
theorem checkIdx_7 : checkIdx 7 = true := by decide +kernel
theorem checkIdx_8 : checkIdx 8 = true := by decide +kernel
theorem checkIdx_9 : checkIdx 9 = true := by decide +kernel
theorem checkIdx_10 : checkIdx 10 = true := by decide +kernel
theorem checkIdx_11 : checkIdx 11 = true := by decide +kernel
theorem checkIdx_12 : checkIdx 12 = true := by decide +kernel

theorem checkIdx_all (i : Nat) (hi : i < 13) : checkIdx i = true := by
  interval_cases i
  · exact checkIdx_0
  · exact checkIdx_1
  · exact checkIdx_2
  · exact checkIdx_3
  · exact checkIdx_4
  · exact checkIdx_5
  · exact checkIdx_6
  · exact checkIdx_7
  · exact checkIdx_8
  · exact checkIdx_9
  · exact checkIdx_10
  · exact checkIdx_11
  · exact checkIdx_12

theorem count_profiles :
    properProfiles.length = 391 ∧ (properProfiles.map fun p => (properExt p).length).sum = 786 := by
  decide +kernel

/-- **Finite gadget certificate**: every pairwise-proper chord profile passes the check. -/
theorem checkProfile_of_mem {p0 p1 p2 p3 p4 : List Nat}
    (h0 : p0 ∈ chordPaths 0) (h1 : p1 ∈ chordPaths 1) (h2 : p2 ∈ chordPaths 2)
    (h3 : p3 ∈ chordPaths 3) (h4 : p4 ∈ chordPaths 4)
    (hp : ∀ a ∈ [p0, p1, p2, p3, p4], ∀ b ∈ [p0, p1, p2, p3, p4], vpathProper a b = true) :
    checkProfile [p0, p1, p2, p3, p4] = true := by
  have hlen : (chordPaths 0).length = 13 := by decide +kernel
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h0
  have hc := checkIdx_all i (hlen ▸ hi)
  unfold checkIdx at hc
  rw [List.getElem?_eq_getElem hi, Option.all_some] at hc
  unfold checkFrom at hc
  rw [List.all_eq_true] at hc
  have c1 := hc p1 (List.mem_filter.mpr ⟨h1, hp _ (by simp) _ (by simp)⟩)
  rw [List.all_eq_true] at c1
  have c2 := c1 p2 (List.mem_filter.mpr ⟨h2, by
    rw [Bool.and_eq_true]; exact ⟨hp _ (by simp) _ (by simp), hp _ (by simp) _ (by simp)⟩⟩)
  rw [List.all_eq_true] at c2
  have c3 := c2 p3 (List.mem_filter.mpr ⟨h3, by
    simp only [Bool.and_eq_true]
    exact ⟨⟨hp _ (by simp) _ (by simp), hp _ (by simp) _ (by simp)⟩, hp _ (by simp) _ (by simp)⟩⟩)
  rw [List.all_eq_true] at c3
  exact c3 p4 (List.mem_filter.mpr ⟨h4, by
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨hp _ (by simp) _ (by simp), hp _ (by simp) _ (by simp)⟩, hp _ (by simp) _ (by simp)⟩,
      hp _ (by simp) _ (by simp)⟩⟩)
/-! ## Real-Valued Convex Family `xParam ε` (`0 < ε ≤ 1`) and 1-Gadget Theorems -/

/-- LP-optimal boundary weight vector over `ℝ`. -/
noncomputable def x0Vec (e : Nat) : ℝ :=
  (x0Num.getD e 0 : ℝ) / 4545338014

/-- Strict interior witness weight vector over `ℝ`. -/
noncomputable def x1Vec (e : Nat) : ℝ :=
  (x1Num.getD e 0 : ℝ) / 10000

/-- Convex combination `x(ε) = (1 - ε) x0 + ε x1` for `ε ∈ (0, 1]`. -/
noncomputable def xParam (ε : ℝ) (e : Nat) : ℝ :=
  (1 - ε) * x0Vec e + ε * x1Vec e

/-- Convex combination `α(ε) = (1 - ε) α0 + ε α1` for `ε ∈ (0, 1]`. -/
noncomputable def alphaParam (ε : ℝ) : ℝ :=
  (1 - ε) * ((a0Num : ℝ) / 4545338014) + ε * ((a1Num : ℝ) / 10000)

lemma xParam_pos {ε : ℝ} (_h0 : 0 < ε) (_h1 : ε ≤ 1) {e : Nat} (he : e < 14) :
    0 < xParam ε e := by
  have _ := _h0; have _ := _h1
  unfold xParam x0Vec x1Vec x0Num x1Num
  interval_cases e <;> simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some] <;> push_cast <;> nlinarith

lemma xParam_nonneg {ε : ℝ} (_h0 : 0 ≤ ε) (_h1 : ε ≤ 1) (e : Nat) :
    0 ≤ xParam ε e := by
  have h1e : 0 ≤ 1 - ε := by linarith
  unfold xParam x0Vec x1Vec
  have hx0 : 0 ≤ (x0Num.getD e 0 : ℝ) / 4545338014 := by positivity
  have hx1 : 0 ≤ (x1Num.getD e 0 : ℝ) / 10000 := by positivity
  nlinarith

lemma alphaParam_pos {ε : ℝ} (_h0 : 0 < ε) (_h1 : ε ≤ 1) :
    0 < alphaParam ε := by
  have h1e : 0 ≤ 1 - ε := by linarith
  unfold alphaParam a0Num a1Num
  nlinarith

lemma alphaParam_lt_one {ε : ℝ} (_h0 : 0 ≤ ε) (_h1 : ε ≤ 1) :
    alphaParam ε < 1 := by
  have _ := _h0; have _ := _h1
  unfold alphaParam a0Num a1Num
  nlinarith


lemma sum_floor_xParam (ε : ℝ) :
    ∑ e ∈ Finset.range 9, xParam ε e = 1 := by
  unfold xParam x0Vec x1Vec x0Num x1Num
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  push_cast
  ring

/-- Chord-confinement guard for `p = 5`, `k = 6`: `y_r(ε) < α(ε)`, that is
`y_r / (6 α) < (k - 1) / (k p) = 1 / 6`. -/
lemma chord_guard_xParam {ε : ℝ} (_h0 : 0 < ε) (_h1 : ε ≤ 1) {r : Nat} (hr : r < 5) :
    xParam ε (9 + r) < alphaParam ε := by
  unfold xParam alphaParam x0Vec x1Vec x0Num x1Num a0Num a1Num
  interval_cases r <;> simp only [Nat.reduceAdd, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some] <;> push_cast <;> nlinarith

lemma sum_chords_xParam (ε : ℝ) :
    ∑ r ∈ Finset.range 5, xParam ε (9 + r) =
      (1 - ε) * (3675280313 / 4545338014) + ε * (8061 / 10000) := by
  unfold xParam x0Vec x1Vec x0Num x1Num
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceAdd,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  push_cast
  ring

private lemma div_2520_cast_eq {m : Nat} (h1 : 1 ≤ m) (h9 : m ≤ 9) :
    ((2520 / m : Nat) : ℝ) = 2520 / (m : ℝ) := by
  interval_cases m <;> norm_num
private lemma edgeLoadIn_le {eprof : List (List Nat)} (hlen : eprof.length = 5)
    (pext : List Nat) (h : Nat) (e : Nat) :
    edgeLoadIn eprof pext h e ≤ 1 + 5 + h := by
  unfold edgeLoadIn
  have hfilt : (eprof.filter fun p => p.contains e).length ≤ 5 := by
    calc (eprof.filter fun p => p.contains e).length
        ≤ eprof.length := List.length_filter_le _ _
      _ = 5 := hlen
  split_ifs <;> omega

private lemma edgeLoadIn_pos_of_mem_prof {eprof : List (List Nat)} {p : List Nat}
    (hp : p ∈ eprof) {e : Nat} (he : e ∈ p) (pext : List Nat) (h : Nat) :
    1 ≤ edgeLoadIn eprof pext h e := by
  unfold edgeLoadIn
  have hmem : p ∈ eprof.filter (fun q => q.contains e) := by
    rw [List.mem_filter]
    exact ⟨hp, List.contains_iff_mem.mpr he⟩
  have hpos : 0 < (eprof.filter fun q => q.contains e).length :=
    List.length_pos_of_mem hmem
  omega

private lemma edgeLoadIn_pos_of_mem_ext {pext : List Nat} {e : Nat} (he : e ∈ pext)
    (eprof : List (List Nat)) {h : Nat} (hh : 1 ≤ h) :
    1 ≤ edgeLoadIn eprof pext h e := by
  unfold edgeLoadIn
  have hc : pext.contains e = true := List.contains_iff_mem.mpr he
  simp only [hc, ↓reduceIte]
  omega

private lemma pathScaledSum_cast_eq (nums : List Nat) {eprof : List (List Nat)}
    (hlen : eprof.length = 5) {pext : List Nat} {h : Nat} (hh : h ≤ 3)
    {p : List Nat} (hnodup : p.Nodup)
    (hpos : ∀ e ∈ p, 1 ≤ edgeLoadIn eprof pext h e) :
    ((pathScaledSum nums eprof pext h p : Nat) : ℝ) =
      2520 * ∑ e ∈ p.toFinset, (nums.getD e 0 : ℝ) / (edgeLoadIn eprof pext h e : ℝ) := by
  unfold pathScaledSum
  rw [Nat.cast_list_sum, List.map_map, Finset.mul_sum]
  -- Convert `∑ e ∈ p.toFinset` to `(p.map ...).sum` using `hnodup`.
  rw [List.sum_toFinset _ hnodup]
  congr 1
  apply List.map_congr_left
  intro e he
  dsimp only [Function.comp]
  push_cast
  have h1 : 1 ≤ edgeLoadIn eprof pext h e := hpos e he
  have h8 : edgeLoadIn eprof pext h e ≤ 9 := by
    have := edgeLoadIn_le hlen pext h e
    omega
  rw [div_2520_cast_eq h1 h8]
  ring

private lemma convex_strict_of_scaled {ε L0 R0 L1 R1 : ℝ}
    (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hle0 : R0 ≤ L0) (hlt1 : R1 < L1) :
    (1 - ε) * (R0 / (2520 * 4545338014)) + ε * (R1 / (2520 * 10000)) <
      (1 - ε) * (L0 / (2520 * 4545338014)) + ε * (L1 / (2520 * 10000)) := by
  have h1e : 0 ≤ 1 - ε := by linarith
  have hterm0 : (1 - ε) * (R0 / (2520 * 4545338014)) ≤ (1 - ε) * (L0 / (2520 * 4545338014)) := by
    apply mul_le_mul_of_nonneg_left _ h1e
    linarith
  have hterm1 : ε * (R1 / (2520 * 10000)) < ε * (L1 / (2520 * 10000)) := by
    apply mul_lt_mul_of_pos_left _ h0
    linarith
  linarith
private lemma devWitness_sound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {vp : Fin 5 → List Nat} (hn : ∀ r, (vp r).Nodup)
    {pext : List Nat} {h : Nat} (hh : h ≤ 2) {r : Nat} (hr : r < 5)
    (hdev : devWitness ([vp 0, vp 1, vp 2, vp 3, vp 4].map edgesOfVPath) pext h r = true) :
    let eprof := [vp 0, vp 1, vp 2, vp 3, vp 4].map edgesOfVPath
    let pr := eprof.getD r []
    (9 + r) ∉ pr ∧
      xParam ε (9 + r) / ((edgeLoadIn eprof pext h (9 + r) : ℝ) + 1) <
        ∑ e ∈ pr.toFinset, xParam ε e / (edgeLoadIn eprof pext h e : ℝ) := by
  set eprof := [vp 0, vp 1, vp 2, vp 3, vp 4].map edgesOfVPath
  set pr := eprof.getD r []
  have hlen : eprof.length = 5 := by simp [eprof]
  have hpr_mem_nodup : pr ∈ eprof ∧ pr.Nodup := by
    dsimp only [pr, eprof]
    interval_cases r
    · exact ⟨by simp [List.getD], by simpa [List.getD] using edgesOfVPath_nodup (hn 0)⟩
    · exact ⟨by simp [List.getD], by simpa [List.getD] using edgesOfVPath_nodup (hn 1)⟩
    · exact ⟨by simp [List.getD], by simpa [List.getD] using edgesOfVPath_nodup (hn 2)⟩
    · exact ⟨by simp [List.getD], by simpa [List.getD] using edgesOfVPath_nodup (hn 3)⟩
    · exact ⟨by simp [List.getD], by simpa [List.getD] using edgesOfVPath_nodup (hn 4)⟩
  unfold devWitness at hdev
  change (if pr.contains (9 + r) then false else
    decide (pathScaledSum x0Num eprof pext h pr ≥
      x0Num.getD (9 + r) 0 * (2520 / (edgeLoadIn eprof pext h (9 + r) + 1))) &&
    decide (pathScaledSum x1Num eprof pext h pr >
      x1Num.getD (9 + r) 0 * (2520 / (edgeLoadIn eprof pext h (9 + r) + 1)))) = true at hdev
  by_cases hcont : pr.contains (9 + r) = true
  · simp only [hcont, ↓reduceIte, Bool.false_eq_true] at hdev
  · simp only [hcont, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hdev
    have hnot_mem : (9 + r) ∉ pr := fun hm ↦ hcont (List.contains_iff_mem.mpr hm)
    refine ⟨hnot_mem, ?_⟩
    have hpos_pr : ∀ e ∈ pr, 1 ≤ edgeLoadIn eprof pext h e :=
      fun e he ↦ edgeLoadIn_pos_of_mem_prof hpr_mem_nodup.1 he pext h
    have hlhs0 := pathScaledSum_cast_eq x0Num hlen (by omega) hpr_mem_nodup.2 hpos_pr
    have hlhs1 := pathScaledSum_cast_eq x1Num hlen (by omega) hpr_mem_nodup.2 hpos_pr
    have hm1 : 1 ≤ edgeLoadIn eprof pext h (9 + r) + 1 := by omega
    have hm8 : edgeLoadIn eprof pext h (9 + r) + 1 ≤ 9 := by
      have := edgeLoadIn_le hlen pext h (9 + r)
      omega
    have hrhs0 :
        ((x0Num.getD (9 + r) 0 * (2520 / (edgeLoadIn eprof pext h (9 + r) + 1)) : Nat) : ℝ) =
          2520 * ((x0Num.getD (9 + r) 0 : ℝ) / ((edgeLoadIn eprof pext h (9 + r) : ℝ) + 1)) := by
      push_cast
      rw [div_2520_cast_eq hm1 hm8]
      push_cast
      ring
    have hrhs1 :
        ((x1Num.getD (9 + r) 0 * (2520 / (edgeLoadIn eprof pext h (9 + r) + 1)) : Nat) : ℝ) =
          2520 * ((x1Num.getD (9 + r) 0 : ℝ) / ((edgeLoadIn eprof pext h (9 + r) : ℝ) + 1)) := by
      push_cast
      rw [div_2520_cast_eq hm1 hm8]
      push_cast
      ring
    have hle0_real :
        ((x0Num.getD (9 + r) 0 * (2520 / (edgeLoadIn eprof pext h (9 + r) + 1)) : Nat) : ℝ) ≤
          ((pathScaledSum x0Num eprof pext h pr : Nat) : ℝ) :=
      Nat.cast_le.mpr hdev.1
    have hlt1_real :
        ((x1Num.getD (9 + r) 0 * (2520 / (edgeLoadIn eprof pext h (9 + r) + 1)) : Nat) : ℝ) <
          ((pathScaledSum x1Num eprof pext h pr : Nat) : ℝ) :=
      Nat.cast_lt.mpr hdev.2
    have hstrict := convex_strict_of_scaled hε0 hε1 hle0_real hlt1_real
    rw [hlhs0, hlhs1, hrhs0, hrhs1] at hstrict
    have hL :
        (1 - ε) * ((2520 * ((x0Num.getD (9 + r) 0 : ℝ) /
            ((edgeLoadIn eprof pext h (9 + r) : ℝ) + 1))) / (2520 * 4545338014)) +
          ε * ((2520 * ((x1Num.getD (9 + r) 0 : ℝ) /
            ((edgeLoadIn eprof pext h (9 + r) : ℝ) + 1))) / (2520 * 10000)) =
        xParam ε (9 + r) / ((edgeLoadIn eprof pext h (9 + r) : ℝ) + 1) := by
      unfold xParam x0Vec x1Vec
      ring
    have hR :
        (1 - ε) * ((2520 * ∑ e ∈ pr.toFinset, (x0Num.getD e 0 : ℝ) /
            (edgeLoadIn eprof pext h e : ℝ)) / (2520 * 4545338014)) +
          ε * ((2520 * ∑ e ∈ pr.toFinset, (x1Num.getD e 0 : ℝ) /
            (edgeLoadIn eprof pext h e : ℝ)) / (2520 * 10000)) =
        ∑ e ∈ pr.toFinset, xParam ε e / (edgeLoadIn eprof pext h e : ℝ) := by
      have hdiv0 :
          (1 - ε) * ((2520 * ∑ e ∈ pr.toFinset, (x0Num.getD e 0 : ℝ) /
              (edgeLoadIn eprof pext h e : ℝ)) / (2520 * 4545338014)) =
            ∑ e ∈ pr.toFinset,
              (1 - ε) * ((x0Num.getD e 0 : ℝ) / 4545338014) / (edgeLoadIn eprof pext h e : ℝ) := by
        rw [show (1 - ε) * ((2520 * ∑ e ∈ pr.toFinset, (x0Num.getD e 0 : ℝ) /
              (edgeLoadIn eprof pext h e : ℝ)) / (2520 * 4545338014)) =
            ((1 - ε) / 4545338014) * ∑ e ∈ pr.toFinset, (x0Num.getD e 0 : ℝ) /
              (edgeLoadIn eprof pext h e : ℝ) by ring]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        ring
      have hdiv1 :
          ε * ((2520 * ∑ e ∈ pr.toFinset, (x1Num.getD e 0 : ℝ) /
              (edgeLoadIn eprof pext h e : ℝ)) / (2520 * 10000)) =
            ∑ e ∈ pr.toFinset,
              ε * ((x1Num.getD e 0 : ℝ) / 10000) / (edgeLoadIn eprof pext h e : ℝ) := by
        rw [show ε * ((2520 * ∑ e ∈ pr.toFinset, (x1Num.getD e 0 : ℝ) /
              (edgeLoadIn eprof pext h e : ℝ)) / (2520 * 10000)) =
            (ε / 10000) * ∑ e ∈ pr.toFinset, (x1Num.getD e 0 : ℝ) /
              (edgeLoadIn eprof pext h e : ℝ) by ring]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        ring
      rw [hdiv0, hdiv1, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      unfold xParam x0Vec x1Vec
      ring
    rw [hL, hR] at hstrict
    exact hstrict

private lemma checkProfile_of_fn {vp : Fin 5 → List Nat}
    (hmem : ∀ r, vp r ∈ genVPaths (chordS r).1 (chordT r).1)
    (hp : ∀ i j, vpathProper (vp i) (vp j) = true) :
    checkProfile [vp 0, vp 1, vp 2, vp 3, vp 4] = true := by
  refine checkProfile_of_mem (hmem 0) (hmem 1) (hmem 2) (hmem 3) (hmem 4) ?_
  intro a ha b hb
  have hex : ∀ c ∈ [vp 0, vp 1, vp 2, vp 3, vp 4], ∃ i, c = vp i := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h | h <;> exact ⟨_, h⟩
  obtain ⟨i, rfl⟩ := hex a ha
  obtain ⟨j, rfl⟩ := hex b hb
  exact hp i j

/-- **One gadget, no external players**: either all five chord players use their chords, or one of
them strictly gains by switching to it. -/
theorem gadget_h0_equilibrium {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {vp : Fin 5 → List Nat}
    (hmem : ∀ r, vp r ∈ genVPaths (chordS r).1 (chordT r).1)
    (hn : ∀ r, (vp r).Nodup) (hp : ∀ i j, vpathProper (vp i) (vp j) = true) :
    let eprof := [vp 0, vp 1, vp 2, vp 3, vp 4].map edgesOfVPath
    eprof = [[9], [10], [11], [12], [13]] ∨
      ∃ r < 5,
        (9 + r) ∉ eprof.getD r [] ∧
        xParam ε (9 + r) / ((edgeLoadIn eprof [] 0 (9 + r) : ℝ) + 1) <
          ∑ e ∈ (eprof.getD r []).toFinset, xParam ε e / (edgeLoadIn eprof [] 0 e : ℝ) := by
  have hchk := checkProfile_of_fn hmem hp
  unfold checkProfile at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.mem_range,
    beq_iff_eq] at hchk
  rcases hchk.1 with h | ⟨r, hr, hdev⟩
  · exact Or.inl h
  · exact Or.inr ⟨r, hr, devWitness_sound hε0 hε1 hn (by omega) hr hdev⟩

/-- **One gadget, `h ≥ 1` external players** sharing the external path `vex`: either a chord player
strictly gains by switching to its chord, or the external path costs more than `α(ε) / h`. -/
theorem gadget_h_pos_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {h : Nat} (hh_pos : 1 ≤ h)
    {vp : Fin 5 → List Nat} {vex : List Nat}
    (hmem : ∀ r, vp r ∈ genVPaths (chordS r).1 (chordT r).1)
    (hex : vex ∈ genVPaths 0 9)
    (hn : ∀ r, (vp r).Nodup) (hnex : vex.Nodup)
    (hp : ∀ i j, vpathProper (vp i) (vp j) = true)
    (hpe : ∀ r, vpathProper vex (vp r) = true) :
    let eprof := [vp 0, vp 1, vp 2, vp 3, vp 4].map edgesOfVPath
    let ex := edgesOfVPath vex
    (∃ r < 5,
      (9 + r) ∉ eprof.getD r [] ∧
      xParam ε (9 + r) / ((edgeLoadIn eprof ex h (9 + r) : ℝ) + 1) <
        ∑ e ∈ (eprof.getD r []).toFinset, xParam ε e / (edgeLoadIn eprof ex h e : ℝ)) ∨
    alphaParam ε / (h : ℝ) <
      ∑ e ∈ ex.toFinset, xParam ε e / (edgeLoadIn eprof ex h e : ℝ) := by
  set eprof := [vp 0, vp 1, vp 2, vp 3, vp 4].map edgesOfVPath with heprof
  set ex := edgesOfVPath vex with hexdef
  have hlen : eprof.length = 5 := by simp [eprof]
  have hex_nodup : ex.Nodup := edgesOfVPath_nodup hnex
  have hchk := checkProfile_of_fn hmem hp
  unfold checkProfile at hchk
  simp only [Bool.and_eq_true] at hchk
  have hpe_all := hchk.2
  rw [List.all_eq_true] at hpe_all
  have hvex_filt : vex ∈ properExt [vp 0, vp 1, vp 2, vp 3, vp 4] := by
    unfold properExt
    rw [List.mem_filter]
    refine ⟨hex, ?_⟩
    simp [hpe]
  have hvex_ok := hpe_all vex hvex_filt
  simp only [Bool.and_eq_true] at hvex_ok
  rw [← heprof, ← hexdef] at hvex_ok
  -- Helper turning `h₀ * pathScaledSum ≥ 2520 * a0Num` and `> 2520 * a1Num` (for `1 ≤ h₀ ≤ 3`)
  -- into `alphaParam ε < (h₀ : ℝ) * ∑ e ∈ ex.toFinset, xParam ε e / edgeLoadIn eprof ex h₀ e`.
  have hext_sound :
      ∀ {h₀ : Nat} (hh₀1 : 1 ≤ h₀) (hh₀3 : h₀ ≤ 3),
        2520 * a0Num ≤ h₀ * pathScaledSum x0Num eprof ex h₀ ex →
        2520 * a1Num < h₀ * pathScaledSum x1Num eprof ex h₀ ex →
        alphaParam ε < (h₀ : ℝ) * ∑ e ∈ ex.toFinset, xParam ε e / (edgeLoadIn eprof ex h₀ e : ℝ) := by
    intro h₀ hh₀1 hh₀3 hge0 hgt1
    have hpos_ex : ∀ e ∈ ex, 1 ≤ edgeLoadIn eprof ex h₀ e :=
      fun e he ↦ edgeLoadIn_pos_of_mem_ext he eprof hh₀1
    have hs0 := pathScaledSum_cast_eq x0Num hlen hh₀3 hex_nodup hpos_ex
    have hs1 := pathScaledSum_cast_eq x1Num hlen hh₀3 hex_nodup hpos_ex
    have hle0_r : ((2520 * a0Num : Nat) : ℝ) ≤ ((h₀ * pathScaledSum x0Num eprof ex h₀ ex : Nat) : ℝ) :=
      Nat.cast_le.mpr hge0
    have hlt1_r : ((2520 * a1Num : Nat) : ℝ) < ((h₀ * pathScaledSum x1Num eprof ex h₀ ex : Nat) : ℝ) :=
      Nat.cast_lt.mpr hgt1
    have hstrict := convex_strict_of_scaled hε0 hε1 hle0_r hlt1_r
    push_cast at hstrict
    rw [hs0, hs1] at hstrict
    have hL :
        (1 - ε) * ((2520 * (a0Num : ℝ)) / (2520 * 4545338014)) +
          ε * ((2520 * (a1Num : ℝ)) / (2520 * 10000)) = alphaParam ε := by
      unfold alphaParam
      ring
    have hR :
        (1 - ε) * (((h₀ : ℝ) * (2520 * ∑ e ∈ ex.toFinset,
            (x0Num.getD e 0 : ℝ) / (edgeLoadIn eprof ex h₀ e : ℝ))) / (2520 * 4545338014)) +
          ε * (((h₀ : ℝ) * (2520 * ∑ e ∈ ex.toFinset,
            (x1Num.getD e 0 : ℝ) / (edgeLoadIn eprof ex h₀ e : ℝ))) / (2520 * 10000)) =
        (h₀ : ℝ) * ∑ e ∈ ex.toFinset, xParam ε e / (edgeLoadIn eprof ex h₀ e : ℝ) := by
      have hd0 :
          (1 - ε) * (((h₀ : ℝ) * (2520 * ∑ e ∈ ex.toFinset,
              (x0Num.getD e 0 : ℝ) / (edgeLoadIn eprof ex h₀ e : ℝ))) / (2520 * 4545338014)) =
            (h₀ : ℝ) * ∑ e ∈ ex.toFinset,
              (1 - ε) * ((x0Num.getD e 0 : ℝ) / 4545338014) / (edgeLoadIn eprof ex h₀ e : ℝ) := by
        rw [show (1 - ε) * (((h₀ : ℝ) * (2520 * ∑ e ∈ ex.toFinset,
              (x0Num.getD e 0 : ℝ) / (edgeLoadIn eprof ex h₀ e : ℝ))) / (2520 * 4545338014)) =
            (h₀ : ℝ) * (((1 - ε) / 4545338014) * ∑ e ∈ ex.toFinset,
              (x0Num.getD e 0 : ℝ) / (edgeLoadIn eprof ex h₀ e : ℝ)) by ring]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _; ring
      have hd1 :
          ε * (((h₀ : ℝ) * (2520 * ∑ e ∈ ex.toFinset,
              (x1Num.getD e 0 : ℝ) / (edgeLoadIn eprof ex h₀ e : ℝ))) / (2520 * 10000)) =
            (h₀ : ℝ) * ∑ e ∈ ex.toFinset,
              ε * ((x1Num.getD e 0 : ℝ) / 10000) / (edgeLoadIn eprof ex h₀ e : ℝ) := by
        rw [show ε * (((h₀ : ℝ) * (2520 * ∑ e ∈ ex.toFinset,
              (x1Num.getD e 0 : ℝ) / (edgeLoadIn eprof ex h₀ e : ℝ))) / (2520 * 10000)) =
            (h₀ : ℝ) * ((ε / 10000) * ∑ e ∈ ex.toFinset,
              (x1Num.getD e 0 : ℝ) / (edgeLoadIn eprof ex h₀ e : ℝ)) by ring]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _; ring
      rw [hd0, hd1, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro e _
      unfold xParam x0Vec x1Vec
      ring
    rw [hL, hR] at hstrict
    exact hstrict
  have hh_real_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh_pos
  by_cases hh2 : h ≤ 2
  · have hh_mem : h ∈ ([1, 2] : List Nat) := by
      interval_cases h <;> simp
    have hh12 := hvex_ok.1
    rw [List.all_eq_true] at hh12
    have hcase := hh12 h hh_mem
    unfold extOk at hcase
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.mem_range] at hcase
    rcases hcase with ⟨hge0, hgt1⟩ | ⟨r, hr, hdev⟩
    · right
      have hlt := hext_sound hh_pos (by omega) hge0 hgt1
      exact (div_lt_iff₀ hh_real_pos).mpr (by linarith)
    · left
      exact ⟨r, hr, devWitness_sound hε0 hε1 hn hh2 hr hdev⟩
  · -- `h ≥ 3`: monotonicity `3 / (b + 3) ≤ h / (b + h)` from the certified `h = 3` external bound!
    right
    have hh3_ge : 3 ≤ h := by omega
    have hh3_cert := hvex_ok.2
    unfold extOk at hh3_cert
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh3_cert
    have hlt3 := hext_sound (by decide) (by decide) hh3_cert.1 hh3_cert.2
    have hmono :
        (3 : ℝ) * ∑ e ∈ ex.toFinset, xParam ε e / (edgeLoadIn eprof ex 3 e : ℝ) ≤
          (h : ℝ) * ∑ e ∈ ex.toFinset, xParam ε e / (edgeLoadIn eprof ex h e : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e he
      have he_mem : e ∈ ex := List.mem_toFinset.mp he
      set b : Nat := (if e < 9 then 1 else 0) + (eprof.filter fun p => p.contains e).length
      have hload3 : edgeLoadIn eprof ex 3 e = b + 3 := by
        simp [edgeLoadIn, b, he_mem]
      have hloadh : edgeLoadIn eprof ex h e = b + h := by
        simp [edgeLoadIn, b, he_mem]
      rw [hload3, hloadh]
      have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      have hh_ge3_r : (3 : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hh3_ge
      have hd3 : (0 : ℝ) < (b : ℝ) + 3 := by linarith
      have hdh : (0 : ℝ) < (b : ℝ) + (h : ℝ) := by linarith
      have hx_nn : 0 ≤ xParam ε e := xParam_nonneg hε0.le hε1 e
      push_cast
      have hfrac : (3 : ℝ) / ((b : ℝ) + 3) ≤ (h : ℝ) / ((b : ℝ) + (h : ℝ)) := by
        rw [div_le_div_iff₀ hd3 hdh]
        nlinarith
      calc (3 : ℝ) * (xParam ε e / ((b : ℝ) + 3))
          = xParam ε e * ((3 : ℝ) / ((b : ℝ) + 3)) := by ring
        _ ≤ xParam ε e * ((h : ℝ) / ((b : ℝ) + (h : ℝ))) :=
            mul_le_mul_of_nonneg_left hfrac hx_nn
        _ = (h : ℝ) * (xParam ε e / ((b : ℝ) + (h : ℝ))) := by ring
    exact (div_lt_iff₀ hh_real_pos).mpr (by linarith)

/-! # Part 3: two-terminal cuts -/


open Finset SimpleGraph

section TwoTerminal

variable {V : Type*}

/-- Predicate that edge `e : Sym2 V` has at least one endpoint in `I : Finset V`. -/
def edgeTouches (I : Finset V) (e : Sym2 V) : Prop :=
  ∃ x ∈ I, x ∈ e

instance decidableEdgeTouches [DecidableEq V] (I : Finset V) (e : Sym2 V) :
    Decidable (edgeTouches I e) := by
  unfold edgeTouches
  infer_instance

@[simp]
lemma edgeTouches_mk (I : Finset V) (u v : V) :
    edgeTouches I s(u, v) ↔ u ∈ I ∨ v ∈ I := by
  unfold edgeTouches
  constructor
  · rintro ⟨x, hxI, hxe⟩
    rcases Sym2.mem_iff.mp hxe with rfl | rfl
    · exact Or.inl hxI
    · exact Or.inr hxI
  · rintro (hu | hv)
    · exact ⟨u, hu, Sym2.mem_mk_left u v⟩
    · exact ⟨v, hv, Sym2.mem_mk_right u v⟩

/-- `I : Finset V` is the strict interior of a two-terminal region of `G` with distinct boundary
terminals `L, R ∉ I` if every neighbor of any `x ∈ I` lies in `I ∪ {L, R}`. -/
structure IsTwoTerminal (G : SimpleGraph V) (I : Finset V) (L R : V) : Prop where
  ne : L ≠ R
  left_notMem : L ∉ I
  right_notMem : R ∉ I
  adj_subset : ∀ ⦃x y : V⦄, x ∈ I → G.Adj x y → y ∈ I ∨ y = L ∨ y = R

/-- Closed-subset invariance along any walk whose traversed edges cannot step out of `S`. -/
lemma walk_closed_mem {G : SimpleGraph V} {S : Set V} {a b : V} (w : G.Walk a b)
    (hclosed : ∀ ⦃x y : V⦄, s(x, y) ∈ w.edges → x ∈ S → y ∈ S)
    (ha : a ∈ S) : b ∈ S := by
  induction w with
  | nil => exact ha
  | @cons _ v _ _ rest ih =>
    have hv : v ∈ S := hclosed List.mem_cons_self ha
    exact ih (fun x y hxy hx ↦ hclosed (List.mem_cons_of_mem _ hxy) hx) hv

/-- Any walk starting inside `I` and ending outside `I` splits at its first exit from `I`, which
must occur at `b = L` or `b = R`. -/
lemma prefix_exit_of_mem {G : SimpleGraph V} {I : Finset V} {L R : V}
    (hI : IsTwoTerminal G I L R) {u t : V} (w : G.Walk u t) (hu : u ∈ I) (ht : t ∉ I) :
    ∃ b : V, (b = L ∨ b = R) ∧
      ∃ (q : G.Walk u b) (w₂ : G.Walk b t),
        w = q.append w₂ ∧
        (∀ e ∈ q.edges, edgeTouches I e) ∧
        (∀ z ∈ q.support, z ∈ I ∨ z = b) := by
  induction w with
  | nil => exact absurd hu ht
  | @cons x y _ hadj rest ih =>
    rcases hI.adj_subset hu hadj with hyI | hyL | hyR
    · obtain ⟨b, hb, q₀, w₂, h_eq, hq_ed, hq_sup⟩ := ih hyI ht
      refine ⟨b, hb, Walk.cons hadj q₀, w₂, ?_, ?_, ?_⟩
      · simp [h_eq]
      · intro e he
        rcases List.mem_cons.mp he with rfl | he₀
        · exact (edgeTouches_mk I x y).mpr (Or.inl hu)
        · exact hq_ed e he₀
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz₀
        · exact Or.inl hu
        · exact hq_sup z hz₀
    · refine ⟨y, Or.inl hyL, Walk.cons hadj Walk.nil, rest, rfl, ?_, ?_⟩
      · intro e he
        simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
        subst he
        exact (edgeTouches_mk I x y).mpr (Or.inl hu)
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz2
        · exact Or.inl hu
        · simp only [Walk.support_nil, List.mem_singleton] at hz2
          exact Or.inr hz2
    · refine ⟨y, Or.inr hyR, Walk.cons hadj Walk.nil, rest, rfl, ?_, ?_⟩
      · intro e he
        simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
        subst he
        exact (edgeTouches_mk I x y).mpr (Or.inl hu)
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz2
        · exact Or.inl hu
        · simp only [Walk.support_nil, List.mem_singleton] at hz2
          exact Or.inr hz2

lemma isPath_of_append_left {G : SimpleGraph V} {a b c : V}
    {q₁ : G.Walk a b} {q₂ : G.Walk b c} (h : (q₁.append q₂).IsPath) :
    q₁.IsPath := by
  have hsup : (q₁.append q₂).support = q₁.support ++ q₂.support.tail := Walk.support_append q₁ q₂
  have hnodup := h.support_nodup
  rw [hsup] at hnodup
  exact Walk.IsPath.mk' hnodup.of_append_left

lemma isPath_of_append_right {G : SimpleGraph V} {a b c : V}
    {q₁ : G.Walk a b} {q₂ : G.Walk b c} (h : (q₁.append q₂).IsPath) :
    q₂.IsPath := by
  have hr : (q₂.reverse.append q₁.reverse).IsPath := by
    rw [← Walk.reverse_append]
    exact h.reverse
  rw [← Walk.reverse_reverse q₂]
  exact (isPath_of_append_left hr).reverse

private lemma orient_boundary_path {G : SimpleGraph V} {L R a b : V}
    (hab : a ≠ b) (ha : a = L ∨ a = R) (hb : b = L ∨ b = R)
    (q : G.Walk a b) (hq : q.IsPath) :
    ∃ Q : G.Path L R,
      (∀ e, e ∈ Q.1.edges ↔ e ∈ q.edges) ∧ (∀ z ∈ Q.1.support, z ∈ q.support) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · exact ⟨⟨q, hq⟩, fun _ ↦ Iff.rfl, fun _ h ↦ h⟩
  · refine ⟨⟨q.reverse, hq.reverse⟩, ?_, ?_⟩
    · intro e
      simp [Walk.edges_reverse]
    · intro z hz
      simpa [Walk.support_reverse] using hz
  · exact absurd rfl hab

private lemma extract_crossing_walk [DecidableEq V] {G : SimpleGraph V} {I : Finset V} {L R : V}
    (hI : IsTwoTerminal G I L R) {s t : V} (w : G.Walk s t) (hw : w.IsPath)
    (hs : s ∉ I) (ht : t ∉ I) (hex : ∃ e ∈ w.edges, edgeTouches I e) :
    ∃ Q : G.Path L R,
      (∀ e ∈ Q.1.edges, e ∈ w.edges ∧ edgeTouches I e) ∧
      (∀ z ∈ Q.1.support, z ∈ I ∨ z = L ∨ z = R) := by
  induction w with
  | nil =>
    rcases hex with ⟨_, hmem, _⟩
    cases hmem
  | @cons x y _ hadj rest ih =>
    have hnodup := List.nodup_cons.mp hw.support_nodup
    have hrest_path : rest.IsPath := Walk.IsPath.mk' hnodup.2
    by_cases hy : y ∈ I
    · have hx_bd : x = L ∨ x = R := by
        rcases hI.adj_subset hy hadj.symm with hxI | hxL | hxR
        · exact absurd hxI hs
        · exact Or.inl hxL
        · exact Or.inr hxR
      obtain ⟨b, hb_bd, q, w₂, hrest_eq, hq_ed, hq_sup⟩ := prefix_exit_of_mem hI rest hy ht
      let q' : G.Walk x b := Walk.cons hadj q
      have hw_eq : Walk.cons hadj rest = q'.append w₂ := by
        simp [q', hrest_eq]
      have hq'_path : q'.IsPath := isPath_of_append_left (hw_eq ▸ hw)
      have hxb : x ≠ b := by
        intro h_eq
        subst h_eq
        have hb_mem : x ∈ q.support := Walk.end_mem_support q
        have hq'_nodup := List.nodup_cons.mp hq'_path.support_nodup
        exact hq'_nodup.1 hb_mem
      obtain ⟨Q, hQ_ed, hQ_sup⟩ := orient_boundary_path hxb hx_bd hb_bd q' hq'_path
      refine ⟨Q, ?_, ?_⟩
      · intro e he
        have he_q' : e ∈ q'.edges := (hQ_ed e).mp he
        refine ⟨?_, ?_⟩
        · rw [hw_eq, Walk.edges_append]
          exact List.mem_append_left _ he_q'
        · rcases List.mem_cons.mp he_q' with rfl | he_q
          · exact (edgeTouches_mk I x y).mpr (Or.inr hy)
          · exact hq_ed e he_q
      · intro z hz
        rcases List.mem_cons.mp (hQ_sup z hz) with rfl | hz_q
        · rcases hx_bd with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rcases hq_sup z hz_q with hzI | rfl
          · exact Or.inl hzI
          · rcases hb_bd with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
    · have hex_rest : ∃ e ∈ rest.edges, edgeTouches I e := by
        rcases hex with ⟨e, he_mem, he_touch⟩
        rcases List.mem_cons.mp he_mem with rfl | he_rest
        · exfalso
          rcases (edgeTouches_mk I x y).mp he_touch with hxI | hyI
          · exact hs hxI
          · exact hy hyI
        · exact ⟨e, he_rest, he_touch⟩
      obtain ⟨Q, hQ_ed, hQ_sup⟩ := ih hrest_path hy ht hex_rest
      exact ⟨Q, fun e he ↦ ⟨List.mem_cons_of_mem _ (hQ_ed e he).1, (hQ_ed e he).2⟩, hQ_sup⟩

/-- **External Path Crossing Lemma**:
Any simple path `p : G.Path s t` with `s ∉ I` and `t ∉ I` that uses an edge incident to `I`
contains a simple sub-path `Q : G.Path L R` supported in `I ∪ {L, R}` whose edges all belong to `p`
and are all incident to `I`. -/
theorem IsTwoTerminal.extract_crossing [DecidableEq V] {G : SimpleGraph V} {I : Finset V}
    {L R : V} (hI : IsTwoTerminal G I L R) {s t : V} (p : G.Path s t)
    (hs : s ∉ I) (ht : t ∉ I) (hex : ∃ e ∈ p.1.edges, edgeTouches I e) :
    ∃ Q : G.Path L R,
      (∀ e ∈ Q.1.edges, e ∈ p.1.edges ∧ edgeTouches I e) ∧
      (∀ z ∈ Q.1.support, z ∈ I ∨ z = L ∨ z = R) :=
  extract_crossing_walk hI p.1 p.2 hs ht hex

/-- Strengthened external crossing decomposition: because `L` and `R` are the only two boundary
terminals of `I` and `p` is duplicate-free, the crossing sub-path `Q : G.Path L R` captures *every*
edge of `p` incident to `I`. -/
theorem IsTwoTerminal.extract_crossing_exact [DecidableEq V] {G : SimpleGraph V} {I : Finset V}
    {L R : V} (hI : IsTwoTerminal G I L R) {s t : V} (p : G.Path s t)
    (hs : s ∉ I) (ht : t ∉ I) (hex : ∃ e ∈ p.1.edges, edgeTouches I e) :
    ∃ Q : G.Path L R,
      (∀ e ∈ Q.1.edges, e ∈ p.1.edges ∧ edgeTouches I e) ∧
      (∀ e ∈ p.1.edges, edgeTouches I e → e ∈ Q.1.edges) ∧
      (∀ z ∈ Q.1.support, z ∈ I ∨ z = L ∨ z = R) := by
  rcases p with ⟨w, hw⟩
  dsimp only at hex ⊢
  induction w with
  | nil =>
    rcases hex with ⟨_, hmem, _⟩
    cases hmem
  | @cons x y _ hadj rest ih =>
    have hnodup := List.nodup_cons.mp hw.support_nodup
    have hrest_path : rest.IsPath := Walk.IsPath.mk' hnodup.2
    by_cases hy : y ∈ I
    · have hx_bd : x = L ∨ x = R := by
        rcases hI.adj_subset hy hadj.symm with hxI | hxL | hxR
        · exact absurd hxI hs
        · exact Or.inl hxL
        · exact Or.inr hxR
      obtain ⟨b, hb_bd, q, w₂, hrest_eq, hq_ed, hq_sup⟩ := prefix_exit_of_mem hI rest hy ht
      let q' : G.Walk x b := Walk.cons hadj q
      have hw_eq : Walk.cons hadj rest = q'.append w₂ := by
        simp [q', hrest_eq]
      have hq'_path : q'.IsPath := isPath_of_append_left (hw_eq ▸ hw)
      have hw₂_path : w₂.IsPath := isPath_of_append_right (hw_eq ▸ hw)
      have hxb : x ≠ b := by
        intro h_eq
        subst h_eq
        exact (List.nodup_cons.mp hq'_path.support_nodup).1 (Walk.end_mem_support q)
      have hb_notI : b ∉ I := by
        rcases hb_bd with rfl | rfl
        · exact hI.left_notMem
        · exact hI.right_notMem
      have hx_not_w₂ : x ∉ w₂.support := by
        intro hx_mem
        have hw_sup : (Walk.cons hadj rest).support = x :: (q.support ++ w₂.support.tail) := by
          rw [hw_eq, Walk.support_append]
          rfl
        have hnot_app : x ∉ q.support ++ w₂.support.tail := by
          have hn := hw.support_nodup
          rw [hw_sup] at hn
          exact (List.nodup_cons.mp hn).1
        have hw₂_sup : w₂.support = b :: w₂.support.tail := by
          cases w₂ <;> rfl
        rw [hw₂_sup] at hx_mem
        rcases List.mem_cons.mp hx_mem with rfl | hx_tail
        · exact hxb rfl
        · exact hnot_app (List.mem_append_right _ hx_tail)
      obtain ⟨Q, hQ_ed, hQ_sup⟩ := orient_boundary_path hxb hx_bd hb_bd q' hq'_path
      refine ⟨Q, ?_, ?_, ?_⟩
      · intro e he
        have he_q' : e ∈ q'.edges := (hQ_ed e).mp he
        refine ⟨?_, ?_⟩
        · rw [hw_eq, Walk.edges_append]
          exact List.mem_append_left _ he_q'
        · rcases List.mem_cons.mp he_q' with rfl | he_q
          · exact (edgeTouches_mk I x y).mpr (Or.inr hy)
          · exact hq_ed e he_q
      · intro e he_w htouch
        rw [hw_eq, Walk.edges_append] at he_w
        rcases List.mem_append.mp he_w with he_q' | he_w₂
        · exact (hQ_ed e).mpr he_q'
        · exfalso
          obtain ⟨Q₂, hQ₂_ed, _⟩ :=
            hI.extract_crossing ⟨w₂, hw₂_path⟩ hb_notI ht ⟨e, he_w₂, htouch⟩
          have hx_in_Q₂ : x ∈ Q₂.1.support := by
            rcases hx_bd with rfl | rfl
            · exact Walk.start_mem_support Q₂.1
            · exact Walk.end_mem_support Q₂.1
          have hx_in_w₂ : x ∈ w₂.support := by
            rcases Q₂ with ⟨wq, _⟩
            dsimp only at hQ₂_ed hx_in_Q₂
            cases wq with
            | nil => exact absurd rfl hI.ne
            | @cons _ v₀ _ _ rest_q =>
              have hfirst : s(L, v₀) ∈ w₂.edges := (hQ₂_ed s(L, v₀) List.mem_cons_self).1
              rcases hx_bd with rfl | rfl
              · exact Walk.fst_mem_support_of_mem_edges w₂ hfirst
              · -- `x = R` is the end vertex of `Walk.cons _ rest_q`
                have hlast_mem :
                    ∀ {a₀ b₀ : V} (wr : G.Walk a₀ b₀),
                      (∀ e' ∈ wr.edges, e' ∈ w₂.edges) → wr.edges ≠ [] → b₀ ∈ w₂.support := by
                  intro a₀ b₀ wr hsub hne
                  induction wr with
                  | nil => exact absurd rfl hne
                  | @cons x₀ y₀ _ _ tail_r ih_r =>
                    cases tail_r with
                    | nil =>
                      exact Walk.snd_mem_support_of_mem_edges w₂ (hsub _ List.mem_cons_self)
                    | cons _ _ =>
                      exact ih_r (fun e' he' ↦ hsub e' (List.mem_cons_of_mem _ he')) (by simp)
                exact hlast_mem _ (fun e' he' ↦ (hQ₂_ed e' he').1) (by simp)
          exact hx_not_w₂ hx_in_w₂
      · intro z hz
        rcases List.mem_cons.mp (hQ_sup z hz) with rfl | hz_q
        · rcases hx_bd with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rcases hq_sup z hz_q with hzI | rfl
          · exact Or.inl hzI
          · rcases hb_bd with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
    · have hnot_xy : ¬ edgeTouches I s(x, y) := by
        intro ht_xy
        rcases (edgeTouches_mk I x y).mp ht_xy with hxI | hyI
        · exact hs hxI
        · exact hy hyI
      have hex_rest : ∃ e ∈ rest.edges, edgeTouches I e := by
        rcases hex with ⟨e, he_mem, he_touch⟩
        rcases List.mem_cons.mp he_mem with rfl | he_rest
        · exact absurd he_touch hnot_xy
        · exact ⟨e, he_rest, he_touch⟩
      obtain ⟨Q, hQ_ed, hQ_all, hQ_sup⟩ := ih hy ht hrest_path hex_rest
      refine ⟨Q, fun e he ↦ ⟨List.mem_cons_of_mem _ (hQ_ed e he).1, (hQ_ed e he).2⟩, ?_, hQ_sup⟩
      intro e he_w htouch
      rcases List.mem_cons.mp he_w with rfl | he_rest
      · exact absurd htouch hnot_xy
      · exact hQ_all e he_rest htouch

/-- Helper for `extract_escape` when the start vertex `s` lies in `I`. -/
private lemma extract_escape_of_start_mem [DecidableEq V] {G : SimpleGraph V} {I : Finset V}
    {L R : V} (hI : IsTwoTerminal G I L R) {s t : V} (w : G.Walk s t) (hw : w.IsPath)
    (hs : s ∈ I) (ht_in : t ∈ I ∨ t = L ∨ t = R)
    (h_out : ∃ e ∈ w.edges, ¬ edgeTouches I e) :
    ∃ Q : G.Path L R, ∀ e ∈ Q.1.edges, e ∈ w.edges ∧ ¬ edgeTouches I e := by
  have h_mid :
      ∃ (b₁ b₂ : V), (b₁ = L ∨ b₁ = R) ∧ (b₂ = L ∨ b₂ = R) ∧
        ∃ mid : G.Walk b₁ b₂,
          mid.IsPath ∧
          (∀ e ∈ mid.edges, e ∈ w.edges) ∧
          (∃ e₀ ∈ mid.edges, ¬ edgeTouches I e₀) := by
    rcases ht_in with htI | ht_bd
    · rcases h_out with ⟨e₀, he₀_w, he₀_not⟩
      have hv_ex : ∃ v_out ∈ w.support, v_out ∉ I := by
        induction e₀ using Sym2.ind with
        | _ u₀ v₀ =>
          have hu_mem : u₀ ∈ w.support := Walk.fst_mem_support_of_mem_edges w he₀_w
          have hnot_or := mt (edgeTouches_mk I u₀ v₀).mpr he₀_not
          exact ⟨u₀, hu_mem, fun huI ↦ hnot_or (Or.inl huI)⟩
      obtain ⟨v_out, hv_mem, hv_notI⟩ := hv_ex
      let w_pre := w.takeUntil v_out hv_mem
      let w_suf := w.dropUntil v_out hv_mem
      have hw_split : w_pre.append w_suf = w := Walk.take_spec w hv_mem
      obtain ⟨b₁, hb₁, q₁, r₁, hpre_eq, hq₁_ed, _⟩ := prefix_exit_of_mem hI w_pre hs hv_notI
      obtain ⟨b₂, hb₂, q₂, r₂, hsuf_eq, hq₂_ed, _⟩ :=
        prefix_exit_of_mem hI w_suf.reverse htI hv_notI
      have hsuf_eq' : w_suf = r₂.reverse.append q₂.reverse := by
        have := congrArg Walk.reverse hsuf_eq
        simpa [Walk.reverse_append] using this
      let mid : G.Walk b₁ b₂ := r₁.append r₂.reverse
      have hw_full : w = q₁.append (mid.append q₂.reverse) := by
        rw [← hw_split, hpre_eq, hsuf_eq']
        simp [mid, Walk.append_assoc]
      have hmid_path : mid.IsPath :=
        isPath_of_append_left (isPath_of_append_right (hw_full ▸ hw))
      have hmid_sub : ∀ e ∈ mid.edges, e ∈ w.edges := by
        intro e he
        rw [hw_full, Walk.edges_append, Walk.edges_append]
        exact List.mem_append_right _ (List.mem_append_left _ he)
      have he₀_mid : e₀ ∈ mid.edges := by
        have he₀_all : e₀ ∈ q₁.edges ++ (mid.edges ++ q₂.reverse.edges) := by
          simpa [hw_full, Walk.edges_append] using he₀_w
        rcases List.mem_append.mp he₀_all with h1 | h23
        · exact absurd (hq₁_ed e₀ h1) he₀_not
        · rcases List.mem_append.mp h23 with h2 | h3
          · exact h2
          · rw [Walk.edges_reverse, List.mem_reverse] at h3
            exact absurd (hq₂_ed e₀ h3) he₀_not
      exact ⟨b₁, b₂, hb₁, hb₂, mid, hmid_path, hmid_sub, e₀, he₀_mid, he₀_not⟩
    · have ht_notI : t ∉ I := by
        rcases ht_bd with rfl | rfl
        · exact hI.left_notMem
        · exact hI.right_notMem
      obtain ⟨b₁, hb₁, q₁, rest₁, hw_eq, hq₁_ed, _⟩ := prefix_exit_of_mem hI w hs ht_notI
      have hrest_path : rest₁.IsPath := isPath_of_append_right (hw_eq ▸ hw)
      rcases h_out with ⟨e₀, he₀_w, he₀_not⟩
      have he₀_rest : e₀ ∈ rest₁.edges := by
        rw [hw_eq, Walk.edges_append] at he₀_w
        rcases List.mem_append.mp he₀_w with h1 | h2
        · exact absurd (hq₁_ed e₀ h1) he₀_not
        · exact h2
      refine ⟨b₁, t, hb₁, ht_bd, rest₁, hrest_path, ?_, e₀, he₀_rest, he₀_not⟩
      intro e he
      rw [hw_eq, Walk.edges_append]
      exact List.mem_append_right _ he
  obtain ⟨b₁, b₂, hb₁, hb₂, mid, hmid_path, hmid_sub, e₀, he₀_mid, he₀_not⟩ := h_mid
  have hb_ne : b₁ ≠ b₂ := by
    intro h_eq
    subst h_eq
    cases mid with
    | nil => cases he₀_mid
    | cons _ tail =>
      exact (List.nodup_cons.mp hmid_path.support_nodup).1 (Walk.end_mem_support tail)
  have hmid_no_touch : ∀ e ∈ mid.edges, ¬ edgeTouches I e := by
    intro e he htouch
    have hb₁_notI : b₁ ∉ I := by
      rcases hb₁ with rfl | rfl
      · exact hI.left_notMem
      · exact hI.right_notMem
    have hb₂_notI : b₂ ∉ I := by
      rcases hb₂ with rfl | rfl
      · exact hI.left_notMem
      · exact hI.right_notMem
    cases mid with
    | nil => cases he
    | @cons _ y₁ _ hadj₁ tail₁ =>
      have hnodup₁ := List.nodup_cons.mp hmid_path.support_nodup
      have hb₁_not_tail : b₁ ∉ tail₁.support := hnodup₁.1
      have htail_path : tail₁.IsPath := Walk.IsPath.mk' hnodup₁.2
      by_cases hy₁ : y₁ ∈ I
      · obtain ⟨b_ex, hb_ex, q_ex, w_after, htail_eq, hq_ex_ed, _⟩ :=
          prefix_exit_of_mem hI tail₁ hy₁ hb₂_notI
        have hb_ex_mem : b_ex ∈ tail₁.support := by
          rw [htail_eq, Walk.support_append]
          exact List.mem_append_left _ (Walk.end_mem_support q_ex)
        have hb_ex_eq : b_ex = b₂ := by
          rcases hb₁ with rfl | rfl <;> rcases hb₂ with rfl | rfl
          · exact absurd rfl hb_ne
          · rcases hb_ex with rfl | rfl
            · exact absurd hb_ex_mem hb₁_not_tail
            · rfl
          · rcases hb_ex with rfl | rfl
            · rfl
            · exact absurd hb_ex_mem hb₁_not_tail
          · exact absurd rfl hb_ne
        subst hb_ex_eq
        have hafter_path : w_after.IsPath := isPath_of_append_right (htail_eq ▸ htail_path)
        have hafter_nil : w_after = Walk.nil := by
          cases w_after with
          | nil => rfl
          | cons _ t_rem =>
            exact absurd (Walk.end_mem_support t_rem)
              (List.nodup_cons.mp hafter_path.support_nodup).1
        have he₀_cons : e₀ = s(b₁, y₁) ∨ e₀ ∈ tail₁.edges :=
          List.mem_cons.mp (by simpa only [Walk.edges_cons] using he₀_mid)
        rcases he₀_cons with h_first | h_tail
        · rw [h_first] at he₀_not
          exact he₀_not ((edgeTouches_mk I b₁ y₁).mpr (Or.inr hy₁))
        · rw [htail_eq, hafter_nil, Walk.append_nil] at h_tail
          exact he₀_not (hq_ex_ed e₀ h_tail)
      · have he_cons : e = s(b₁, y₁) ∨ e ∈ tail₁.edges :=
          List.mem_cons.mp (by simpa only [Walk.edges_cons] using he)
        have he_tail : e ∈ tail₁.edges := by
          rcases he_cons with rfl | he_t
          · exfalso
            rcases (edgeTouches_mk I b₁ y₁).mp htouch with h1 | h2
            · exact hb₁_notI h1
            · exact hy₁ h2
          · exact he_t
        obtain ⟨Q_in, hQin_ed, _⟩ :=
          hI.extract_crossing ⟨tail₁, htail_path⟩ hy₁ hb₂_notI ⟨e, he_tail, htouch⟩
        have hsup_sub :
            ∀ {a₀ b₀ : V} (wq : G.Walk a₀ b₀),
              wq.edges ≠ [] →
              (∀ e' ∈ wq.edges, e' ∈ tail₁.edges) →
              ∀ z' ∈ wq.support, z' ∈ tail₁.support := by
          intro a₀ b₀ wq hne hsub z' hz'
          induction wq with
          | nil => exact absurd rfl hne
          | @cons x₀ y₀ _ _ rest_q ih_q =>
            have he_xy : s(x₀, y₀) ∈ tail₁.edges := hsub s(x₀, y₀) List.mem_cons_self
            rcases List.mem_cons.mp hz' with rfl | hz_rest
            · exact Walk.fst_mem_support_of_mem_edges tail₁ he_xy
            · cases rest_q with
              | nil =>
                simp only [Walk.support_nil, List.mem_singleton] at hz_rest
                subst hz_rest
                exact Walk.snd_mem_support_of_mem_edges tail₁ he_xy
              | cons _ _ =>
                exact ih_q (by simp) (fun e' he' ↦ hsub e' (List.mem_cons_of_mem _ he')) hz_rest
        have hQin_ne : Q_in.1.edges ≠ [] := by
          rcases Q_in with ⟨wq, _⟩
          dsimp only
          cases wq with
          | nil => exact absurd rfl hI.ne
          | cons _ _ => simp
        have hb₁_in_Q : b₁ ∈ Q_in.1.support := by
          rcases hb₁ with rfl | rfl
          · exact Walk.start_mem_support Q_in.1
          · exact Walk.end_mem_support Q_in.1
        exact hb₁_not_tail
          (hsup_sub Q_in.1 hQin_ne (fun e' he' ↦ (hQin_ed e' he').1) b₁ hb₁_in_Q)
  obtain ⟨Q, hQ_ed, _⟩ := orient_boundary_path hb_ne hb₁ hb₂ mid hmid_path
  exact ⟨Q, fun e he ↦ ⟨hmid_sub e ((hQ_ed e).mp he), hmid_no_touch e ((hQ_ed e).mp he)⟩⟩

/-- **Internal Path Escape Lemma**:
Any simple path `p : G.Path s t` between two vertices of `I ∪ {L, R}` with `s ∈ I ∨ t ∈ I` that
uses at least one edge not incident to `I` contains a simple sub-path `Q : G.Path L R` whose edges
all belong to `p` and are all disjoint from `I`. -/
theorem IsTwoTerminal.extract_escape [DecidableEq V] {G : SimpleGraph V} {I : Finset V} {L R : V}
    (hI : IsTwoTerminal G I L R) {s t : V} (p : G.Path s t)
    (hs_in : s ∈ I ∨ s = L ∨ s = R) (ht_in : t ∈ I ∨ t = L ∨ t = R)
    (h_one : s ∈ I ∨ t ∈ I)
    (h_out : ∃ e ∈ p.1.edges, ¬ edgeTouches I e) :
    ∃ Q : G.Path L R, ∀ e ∈ Q.1.edges, e ∈ p.1.edges ∧ ¬ edgeTouches I e := by
  rcases h_one with hsI | htI
  · exact extract_escape_of_start_mem hI p.1 p.2 hsI ht_in h_out
  · rcases h_out with ⟨e₀, he₀, hnot₀⟩
    have he₀_rev : e₀ ∈ p.1.reverse.edges := by
      simpa [Walk.edges_reverse] using he₀
    obtain ⟨Q, hQ⟩ :=
      extract_escape_of_start_mem hI p.1.reverse p.2.reverse htI hs_in ⟨e₀, he₀_rev, hnot₀⟩
    refine ⟨Q, fun e he ↦ ?_⟩
    obtain ⟨he_rev, hnot⟩ := hQ e he
    rw [Walk.edges_reverse, List.mem_reverse] at he_rev
    exact ⟨he_rev, hnot⟩

private lemma support_takeUntil_eq_takeTo [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (y : V) (hy : y ∈ w.support) :
    (w.takeUntil y hy).support = takeTo y w.support := by
  induction w with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hy
    subst hy
    simp [Walk.takeUntil, takeTo]
  | @cons u v _ hadj rest ih =>
    by_cases huy : u = y
    · subst huy
      simp [Walk.takeUntil, takeTo]
    · have hbeq : (u == y) = false := beq_false_of_ne huy
      have hy_rest : y ∈ rest.support := by
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact absurd rfl huy
        · exact hmem
      simp [Walk.takeUntil, huy, takeTo, hbeq, ih hy_rest]

/-- Extracting the oriented sub-path between any two vertices `x, y ∈ p.1.support` along a simple
path `p : G.Path a b` yields a simple path `Q : G.Path x y` with `Q.1.edges ⊆ p.1.edges` and
`Q.1.support = betweenList x y p.1.support`. -/
lemma subpath_of_betweenList [DecidableEq V] {G : SimpleGraph V} {a b x y : V}
    (p : G.Path a b) (hx : x ∈ p.1.support) (hy : y ∈ p.1.support) :
    ∃ Q : G.Path x y,
      (∀ e ∈ Q.1.edges, e ∈ p.1.edges) ∧
      Q.1.support = betweenList x y p.1.support := by
  rcases p with ⟨w, hw⟩
  dsimp only at hx hy ⊢
  induction w with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hx hy
    subst hx; subst hy
    exact ⟨⟨Walk.nil, Walk.IsPath.nil⟩, fun _ h ↦ h, by simp [betweenList, takeTo]⟩
  | @cons u v _ hadj rest ih =>
    by_cases hux : u = x
    · subst hux
      let qt := (Walk.cons hadj rest).takeUntil y hy
      have hqt_spec := Walk.take_spec (Walk.cons hadj rest) hy
      have hqt_path : qt.IsPath := isPath_of_append_left (hqt_spec ▸ hw)
      refine ⟨⟨qt, hqt_path⟩, ?_, ?_⟩
      · intro e he
        rw [← hqt_spec, Walk.edges_append]
        exact List.mem_append_left _ he
      · rw [support_takeUntil_eq_takeTo]
        simp [betweenList]
    · have hbeq_ux : (u == x) = false := beq_false_of_ne hux
      by_cases huy : u = y
      · subst huy
        let qt := (Walk.cons hadj rest).takeUntil x hx
        have hqt_spec := Walk.take_spec (Walk.cons hadj rest) hx
        have hqt_path : qt.IsPath := isPath_of_append_left (hqt_spec ▸ hw)
        refine ⟨⟨qt.reverse, hqt_path.reverse⟩, ?_, ?_⟩
        · intro e he
          rw [Walk.edges_reverse, List.mem_reverse] at he
          rw [← hqt_spec, Walk.edges_append]
          exact List.mem_append_left _ he
        · rw [Walk.support_reverse, support_takeUntil_eq_takeTo]
          simp [betweenList, hbeq_ux]
      · have hbeq_uy : (u == y) = false := beq_false_of_ne huy
        have hnodup := List.nodup_cons.mp hw.support_nodup
        have hrest_path : rest.IsPath := Walk.IsPath.mk' hnodup.2
        have hx_rest : x ∈ rest.support := (List.mem_cons.mp hx).resolve_left (Ne.symm hux)
        have hy_rest : y ∈ rest.support := (List.mem_cons.mp hy).resolve_left (Ne.symm huy)
        obtain ⟨Q, hQ_ed, hQ_sup⟩ := ih hrest_path hx_rest hy_rest
        refine ⟨Q, fun e he ↦ List.mem_cons_of_mem _ (hQ_ed e he), ?_⟩
        simpa [betweenList, hbeq_ux, hbeq_uy] using hQ_sup

/-- If a simple path `p : G.Path a b` traverses the direct edge `s(a, b)`, then `s(a, b)` is the
only edge of `p`. -/
lemma isPath_edges_eq_singleton_of_mem {G : SimpleGraph V} {a b : V} (p : G.Path a b)
    (hmem : s(a, b) ∈ p.1.edges) :
    p.1.edges = [s(a, b)] := by
  rcases p with ⟨w, hw⟩
  dsimp only at hmem ⊢
  cases w with
  | nil => cases hmem
  | @cons _ v _ hadj rest =>
    have hnodup := List.nodup_cons.mp hw.support_nodup
    rcases List.mem_cons.mp hmem with h_eq | h_rest
    · dsimp only [Dart.edge] at h_eq
      rw [Sym2.eq_iff] at h_eq
      rcases h_eq with ⟨_, rfl⟩ | ⟨h1, rfl⟩
      · cases rest with
        | nil => rfl
        | cons _ tail =>
          exact absurd (Walk.end_mem_support tail) (List.nodup_cons.mp hnodup.2).1
      · exact absurd h1 hadj.ne
    · exact absurd (Walk.fst_mem_support_of_mem_edges rest h_rest) hnodup.1

end TwoTerminal


/-! # Part 4: the recursive graph and game -/


open Finset SimpleGraph

/-- A single descent step from a block into one of its `6 × 9 × 6 = 324` floor sub-edges. -/
abbrev BlockStep : Type := Fin 6 × Fin 9 × Fin 6

/-- Address of a recursive block at depth `d < t`. -/
abbrev Addr (t : Nat) : Type := Σ d : Fin t, (Fin d.1 → BlockStep)

instance instDecidableEqAddr (t : Nat) : DecidableEq (Addr t) := by
  infer_instance

/-- Child block address obtained by appending `step : BlockStep` at depth `d` when `d + 1 < t`. -/
def childAddr {t : Nat} (addr : Addr t) (h : addr.1.1 + 1 < t) (step : BlockStep) : Addr t :=
  ⟨⟨addr.1.1 + 1, h⟩, Fin.snoc addr.2 step⟩

/-- Vertices of the depth-`t` recursive network design game (constructed without quotients). -/
inductive PosVertex (t : Nat) where
  | rootL : PosVertex t
  | rootR : PosVertex t
  | joinV (addr : Addr t) (q : Fin 5) : PosVertex t
  | mainIntV (addr : Addr t) (q : Fin 6) (m : Fin 8) : PosVertex t
  | subIntV (addr : Addr t) (q : Fin 6) (seg : Fin 9) (s : Fin 5) : PosVertex t
  deriving DecidableEq

instance instFintypePosVertex (t : Nat) : Fintype (PosVertex t) :=
  Fintype.ofEquiv
    (Bool ⊕ (Addr t × (Fin 5 ⊕ (Fin 6 × Fin 8) ⊕ (Fin 6 × Fin 9 × Fin 5))))
    { toFun := fun
        | Sum.inl false => .rootL
        | Sum.inl true => .rootR
        | Sum.inr ⟨a, Sum.inl q⟩ => .joinV a q
        | Sum.inr ⟨a, Sum.inr (Sum.inl ⟨q, m⟩)⟩ => .mainIntV a q m
        | Sum.inr ⟨a, Sum.inr (Sum.inr ⟨q, seg, s⟩)⟩ => .subIntV a q seg s
      invFun := fun
        | .rootL => Sum.inl false
        | .rootR => Sum.inl true
        | .joinV a q => Sum.inr ⟨a, Sum.inl q⟩
        | .mainIntV a q m => Sum.inr ⟨a, Sum.inr (Sum.inl ⟨q, m⟩)⟩
        | .subIntV a q seg s => Sum.inr ⟨a, Sum.inr (Sum.inr ⟨q, seg, s⟩)⟩
      left_inv := by
        rintro ((_ | _) | ⟨a, q | ⟨q, m⟩ | ⟨q, seg, s⟩⟩) <;> rfl
      right_inv := by
        rintro (_ | _ | _ | _ | _) <;> rfl }

/-- Creation depth of a vertex (`0` for `rootL`/`rootR`, `addr.depth + 1` for vertices created
inside block `addr`). -/
def vertexDepth {t : Nat} : PosVertex t → Nat
  | .rootL => 0
  | .rootR => 0
  | .joinV addr _ => addr.1.1 + 1
  | .mainIntV addr _ _ => addr.1.1 + 1
  | .subIntV addr _ _ _ => addr.1.1 + 1

@[simp] lemma vertexDepth_rootL {t : Nat} : vertexDepth (.rootL : PosVertex t) = 0 := rfl
@[simp] lemma vertexDepth_rootR {t : Nat} : vertexDepth (.rootR : PosVertex t) = 0 := rfl
@[simp] lemma vertexDepth_joinV {t : Nat} (a : Addr t) (q : Fin 5) :
    vertexDepth (.joinV a q) = a.1.1 + 1 := rfl
@[simp] lemma vertexDepth_mainIntV {t : Nat} (a : Addr t) (q : Fin 6) (m : Fin 8) :
    vertexDepth (.mainIntV a q m) = a.1.1 + 1 := rfl
@[simp] lemma vertexDepth_subIntV {t : Nat} (a : Addr t) (q : Fin 6) (seg : Fin 9) (s : Fin 5) :
    vertexDepth (.subIntV a q seg s) = a.1.1 + 1 := rfl

/-- Given a block's outer endpoints `(bL, bR)`, returns the 7 series chain boundary vertices
`a_0 = bL, a_1, …, a_5, a_6 = bR` across its `k = 6` gadgets. -/
def gadgetChainAt {t : Nat} (addr : Addr t) (bL bR : PosVertex t) (i : Fin 7) : PosVertex t :=
  if h0 : i.1 = 0 then bL
  else if h6 : i.1 = 6 then bR
  else .joinV addr ⟨i.1 - 1, by omega⟩

/-- Given `(bL, bR)`, returns the 10 main vertices `v_0, …, v_9` of gadget `q : Fin 6`. -/
def gadgetVertAt {t : Nat} (addr : Addr t) (bL bR : PosVertex t) (q : Fin 6) (u : Fin 10) :
    PosVertex t :=
  if h0 : u.1 = 0 then gadgetChainAt addr bL bR q.castSucc
  else if h7 : u.1 = 9 then gadgetChainAt addr bL bR q.succ
  else .mainIntV addr q ⟨u.1 - 1, by omega⟩

/-- Given `(bL, bR)`, returns the 7 subdivision vertices `u_0, …, u_6` of floor segment `seg` in
gadget `q`. -/
def subVertAt {t : Nat} (addr : Addr t) (bL bR : PosVertex t) (q : Fin 6) (seg : Fin 9)
    (s : Fin 7) : PosVertex t :=
  if h0 : s.1 = 0 then gadgetVertAt addr bL bR q seg.castSucc
  else if h6 : s.1 = 6 then gadgetVertAt addr bL bR q seg.succ
  else .subIntV addr q seg ⟨s.1 - 1, by omega⟩

/-- Outer boundary endpoints `(blockEndL, blockEndR)` of block `(d, hd, f)` defined recursively on
depth `d`. -/
def blockEndsAux {t : Nat} :
    (d : Nat) → (hd : d < t) → (Fin d → BlockStep) → PosVertex t × PosVertex t
  | 0, _, _ => (.rootL, .rootR)
  | d + 1, hd, f =>
    let hd' : d < t := Nat.lt_of_succ_lt hd
    let pf : Fin d → BlockStep := Fin.init f
    let pAddr : Addr t := ⟨⟨d, hd'⟩, pf⟩
    let (pL, pR) := blockEndsAux d hd' pf
    let (q, seg, sub) := f (Fin.last d)
    (subVertAt pAddr pL pR q seg sub.castSucc, subVertAt pAddr pL pR q seg sub.succ)

def blockEndL {t : Nat} (addr : Addr t) : PosVertex t :=
  (blockEndsAux addr.1.1 addr.1.2 addr.2).1

def blockEndR {t : Nat} (addr : Addr t) : PosVertex t :=
  (blockEndsAux addr.1.1 addr.1.2 addr.2).2

def gadgetChain {t : Nat} (addr : Addr t) (i : Fin 7) : PosVertex t :=
  gadgetChainAt addr (blockEndL addr) (blockEndR addr) i

def gadgetEndL {t : Nat} (addr : Addr t) (q : Fin 6) : PosVertex t :=
  gadgetChain addr q.castSucc

def gadgetEndR {t : Nat} (addr : Addr t) (q : Fin 6) : PosVertex t :=
  gadgetChain addr q.succ

def gadgetVert {t : Nat} (addr : Addr t) (q : Fin 6) (u : Fin 10) : PosVertex t :=
  gadgetVertAt addr (blockEndL addr) (blockEndR addr) q u

def subVert {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 9) (s : Fin 7) : PosVertex t :=
  subVertAt addr (blockEndL addr) (blockEndR addr) q seg s

@[simp] lemma gadgetChain_zero {t : Nat} (addr : Addr t) :
    gadgetChain addr 0 = blockEndL addr := rfl

@[simp] lemma gadgetChain_six {t : Nat} (addr : Addr t) :
    gadgetChain addr 6 = blockEndR addr := rfl

lemma gadgetChain_eq_ite {t : Nat} (addr : Addr t) (i : Fin 7) :
    gadgetChain addr i =
      if h0 : i.1 = 0 then blockEndL addr
      else if h6 : i.1 = 6 then blockEndR addr
      else .joinV addr ⟨i.1 - 1, by omega⟩ := rfl

@[simp] lemma gadgetVert_zero {t : Nat} (addr : Addr t) (q : Fin 6) :
    gadgetVert addr q 0 = gadgetChain addr q.castSucc := rfl

@[simp] lemma gadgetVert_seven {t : Nat} (addr : Addr t) (q : Fin 6) :
    gadgetVert addr q 9 = gadgetChain addr q.succ := rfl

lemma gadgetVert_eq_ite {t : Nat} (addr : Addr t) (q : Fin 6) (u : Fin 10) :
    gadgetVert addr q u =
      if h0 : u.1 = 0 then gadgetChain addr q.castSucc
      else if h7 : u.1 = 9 then gadgetChain addr q.succ
      else .mainIntV addr q ⟨u.1 - 1, by omega⟩ := rfl

@[simp] lemma subVert_zero {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 9) :
    subVert addr q seg 0 = gadgetVert addr q seg.castSucc := rfl

@[simp] lemma subVert_six {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 9) :
    subVert addr q seg 6 = gadgetVert addr q seg.succ := rfl

lemma subVert_eq_ite {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 9) (s : Fin 7) :
    subVert addr q seg s =
      if h0 : s.1 = 0 then gadgetVert addr q seg.castSucc
      else if h6 : s.1 = 6 then gadgetVert addr q seg.succ
      else .subIntV addr q seg ⟨s.1 - 1, by omega⟩ := rfl

lemma blockEndL_child {t : Nat} (addr : Addr t) (h : addr.1.1 + 1 < t)
    (q : Fin 6) (seg : Fin 9) (sub : Fin 6) :
    blockEndL (childAddr addr h (q, seg, sub)) = subVert addr q seg sub.castSucc := by
  simp [blockEndL, blockEndR, childAddr, blockEndsAux, subVert, Fin.init_snoc, Fin.snoc_last]

lemma blockEndR_child {t : Nat} (addr : Addr t) (h : addr.1.1 + 1 < t)
    (q : Fin 6) (seg : Fin 9) (sub : Fin 6) :
    blockEndR (childAddr addr h (q, seg, sub)) = subVert addr q seg sub.succ := by
  simp [blockEndL, blockEndR, childAddr, blockEndsAux, subVert, Fin.init_snoc, Fin.snoc_last]

private lemma vertexDepth_subVertAt_le {t : Nat} (addr : Addr t) (bL bR : PosVertex t)
    (hL : vertexDepth bL ≤ addr.1.1) (hR : vertexDepth bR ≤ addr.1.1)
    (q : Fin 6) (seg : Fin 9) (s : Fin 7) :
    vertexDepth (subVertAt addr bL bR q seg s) ≤ addr.1.1 + 1 := by
  unfold subVertAt gadgetVertAt gadgetChainAt
  split_ifs <;>
    (try simp only [vertexDepth_joinV, vertexDepth_mainIntV, vertexDepth_subIntV]) <;> omega

lemma vertexDepth_blockEnds_le {t : Nat} (addr : Addr t) :
    vertexDepth (blockEndL addr) ≤ addr.1.1 ∧ vertexDepth (blockEndR addr) ≤ addr.1.1 := by
  rcases addr with ⟨⟨d, hd⟩, f⟩
  dsimp only [blockEndL, blockEndR]
  induction d with
  | zero =>
    simp [blockEndsAux]
  | succ d ih =>
    have hd' : d < t := Nat.lt_of_succ_lt hd
    obtain ⟨h1, h2⟩ := ih hd' (Fin.init f)
    dsimp only [blockEndsAux]
    exact ⟨vertexDepth_subVertAt_le ⟨⟨d, hd'⟩, Fin.init f⟩ _ _ h1 h2 _ _ _,
      vertexDepth_subVertAt_le ⟨⟨d, hd'⟩, Fin.init f⟩ _ _ h1 h2 _ _ _⟩

lemma vertexDepth_gadgetChain_le {t : Nat} (addr : Addr t) (i : Fin 7) :
    vertexDepth (gadgetChain addr i) ≤ addr.1.1 + 1 := by
  obtain ⟨hL, hR⟩ := vertexDepth_blockEnds_le addr
  rw [gadgetChain_eq_ite]
  split_ifs <;> (try simp only [vertexDepth_joinV]) <;> omega

lemma vertexDepth_gadgetVert_le {t : Nat} (addr : Addr t) (q : Fin 6) (u : Fin 10) :
    vertexDepth (gadgetVert addr q u) ≤ addr.1.1 + 1 := by
  have hc1 := vertexDepth_gadgetChain_le addr q.castSucc
  have hc2 := vertexDepth_gadgetChain_le addr q.succ
  rw [gadgetVert_eq_ite]
  split_ifs <;> (try simp only [vertexDepth_mainIntV]) <;> omega

lemma gadgetVert_ne_subIntV_ge {t : Nat} (addr addr' : Addr t) (hge : addr.1.1 ≤ addr'.1.1)
    (q q' : Fin 6) (u : Fin 10) (seg' : Fin 9) (s' : Fin 5) :
    gadgetVert addr q u ≠ .subIntV addr' q' seg' s' := by
  obtain ⟨hL, hR⟩ := vertexDepth_blockEnds_le addr
  rw [gadgetVert_eq_ite, gadgetChain_eq_ite, gadgetChain_eq_ite]
  split_ifs
  · intro h; rw [h] at hL; simp at hL; omega
  · intro h; rw [h] at hR; simp at hR; omega
  · intro h; cases h
  · intro h; rw [h] at hL; simp at hL; omega
  · intro h; rw [h] at hR; simp at hR; omega
  · intro h; cases h
  · intro h; cases h

lemma gadgetChain_ne_mainIntV_ge {t : Nat} (addr addr' : Addr t) (hge : addr.1.1 ≤ addr'.1.1)
    (i : Fin 7) (q' : Fin 6) (m' : Fin 8) :
    gadgetChain addr i ≠ .mainIntV addr' q' m' := by
  obtain ⟨hL, hR⟩ := vertexDepth_blockEnds_le addr
  rw [gadgetChain_eq_ite]
  split_ifs
  · intro h; rw [h] at hL; simp at hL; omega
  · intro h; rw [h] at hR; simp at hR; omega
  · intro h; cases h

private lemma gadgetChain_ne_subIntV_ge {t : Nat} (addr addr' : Addr t) (hge : addr.1.1 ≤ addr'.1.1)
    (i : Fin 7) (q' : Fin 6) (seg' : Fin 9) (s' : Fin 5) :
    gadgetChain addr i ≠ .subIntV addr' q' seg' s' := by
  obtain ⟨hL, hR⟩ := vertexDepth_blockEnds_le addr
  rw [gadgetChain_eq_ite]
  split_ifs
  · intro h; rw [h] at hL; simp at hL; omega
  · intro h; rw [h] at hR; simp at hR; omega
  · intro h; cases h

lemma subVert_castSucc_ne_succ {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 9) (sub : Fin 6) :
    subVert addr q seg sub.castSucc ≠ subVert addr q seg sub.succ := by
  fin_cases sub
  · exact gadgetVert_ne_subIntV_ge addr addr (le_refl _) q q seg.castSucc seg 0
  all_goals try exact (gadgetVert_ne_subIntV_ge addr addr (le_refl _) q q seg.succ seg 4).symm
  all_goals intro h; simp [subVert, subVertAt] at h

lemma blockEndL_ne_blockEndR {t : Nat} (addr : Addr t) :
    blockEndL addr ≠ blockEndR addr := by
  rcases addr with ⟨⟨d, hd⟩, f⟩
  cases d with
  | zero =>
    simp [blockEndL, blockEndR, blockEndsAux]
  | succ d =>
    let hd' : d < t := Nat.lt_of_succ_lt hd
    let pAddr : Addr t := ⟨⟨d, hd'⟩, Fin.init f⟩
    rcases hstep : f (Fin.last d) with ⟨q, seg, sub⟩
    have hL : blockEndL ⟨⟨d + 1, hd⟩, f⟩ = subVert pAddr q seg sub.castSucc := by
      simp [blockEndL, blockEndsAux, pAddr, subVert, blockEndR, hstep]
    have hR : blockEndR ⟨⟨d + 1, hd⟩, f⟩ = subVert pAddr q seg sub.succ := by
      simp [blockEndR, blockEndsAux, pAddr, subVert, blockEndL, hstep]
    rw [hL, hR]
    exact subVert_castSucc_ne_succ pAddr q seg sub

lemma gadgetChain_injective {t : Nat} (addr : Addr t) :
    Function.Injective (gadgetChain addr) := by
  intro i j hij
  obtain ⟨hL, hR⟩ := vertexDepth_blockEnds_le addr
  have hLR := blockEndL_ne_blockEndR addr
  rw [gadgetChain_eq_ite addr i, gadgetChain_eq_ite addr j] at hij
  split_ifs at hij
  · exact Fin.ext (by omega)
  · exact absurd hij hLR
  · exfalso; rw [hij] at hL; simp at hL
  · exact absurd hij.symm hLR
  · exact Fin.ext (by omega)
  · exfalso; rw [hij] at hR; simp at hR
  · exfalso; rw [← hij] at hL; simp at hL
  · exfalso; rw [← hij] at hR; simp at hR
  · injection hij with _ hq
    have hv := congrArg Fin.val hq
    dsimp only at hv
    exact Fin.ext (by omega)

lemma gadgetEndL_ne_gadgetEndR {t : Nat} (addr : Addr t) (q : Fin 6) :
    gadgetEndL addr q ≠ gadgetEndR addr q := by
  intro h
  have heq := gadgetChain_injective addr h
  exact Nat.ne_of_lt (Nat.lt_succ_self q.1) (congrArg Fin.val heq)

lemma gadgetVert_injective {t : Nat} (addr : Addr t) (q : Fin 6) :
    Function.Injective (gadgetVert addr q) := by
  intro u v huv
  have hLR := gadgetEndL_ne_gadgetEndR addr q
  have hneL : ∀ m : Fin 8, gadgetChain addr q.castSucc ≠ .mainIntV addr q m :=
    gadgetChain_ne_mainIntV_ge addr addr (le_refl _) q.castSucc q
  have hneR : ∀ m : Fin 8, gadgetChain addr q.succ ≠ .mainIntV addr q m :=
    gadgetChain_ne_mainIntV_ge addr addr (le_refl _) q.succ q
  rw [gadgetVert_eq_ite addr q u, gadgetVert_eq_ite addr q v] at huv
  split_ifs at huv
  · exact Fin.ext (by omega)
  · exact absurd huv hLR
  · exact absurd huv (hneL _)
  · exact absurd huv.symm hLR
  · exact Fin.ext (by omega)
  · exact absurd huv (hneR _)
  · exact absurd huv.symm (hneL _)
  · exact absurd huv.symm (hneR _)
  · injection huv with _ _ hm
    have hv := congrArg Fin.val hm
    dsimp only at hv
    exact Fin.ext (by omega)

lemma subVert_injective {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 9) :
    Function.Injective (subVert addr q seg) := by
  intro a b hab
  have hLR : gadgetVert addr q seg.castSucc ≠ gadgetVert addr q seg.succ := fun h ↦
    Nat.ne_of_lt (Nat.lt_succ_self seg.1) (congrArg Fin.val (gadgetVert_injective addr q h))
  have hneL : ∀ s : Fin 5, gadgetVert addr q seg.castSucc ≠ .subIntV addr q seg s :=
    gadgetVert_ne_subIntV_ge addr addr (le_refl _) q q seg.castSucc seg
  have hneR : ∀ s : Fin 5, gadgetVert addr q seg.succ ≠ .subIntV addr q seg s :=
    gadgetVert_ne_subIntV_ge addr addr (le_refl _) q q seg.succ seg
  rw [subVert_eq_ite addr q seg a, subVert_eq_ite addr q seg b] at hab
  split_ifs at hab
  · exact Fin.ext (by omega)
  · exact absurd hab hLR
  · exact absurd hab (hneL _)
  · exact absurd hab.symm hLR
  · exact Fin.ext (by omega)
  · exact absurd hab (hneR _)
  · exact absurd hab.symm (hneL _)
  · exact absurd hab.symm (hneR _)
  · injection hab with _ _ _ hs
    have hv := congrArg Fin.val hs
    dsimp only at hv
    exact Fin.ext (by omega)

/-! ## Players, Direct Edges, and Bijection with Graph Edges -/

/-- Players of the depth-`t` network design game: 1 roof player, `6 × 5` chord players per block,
and `6 × 9 × 6` floor sub-edge players per block. -/
inductive PosPlayer (t : Nat) where
  | roof : PosPlayer t
  | chord (addr : Addr t) (q : Fin 6) (r : Fin 5) : PosPlayer t
  | floor (addr : Addr t) (q : Fin 6) (seg : Fin 9) (sub : Fin 6) : PosPlayer t
  deriving DecidableEq

/-- Canonical equivalence decomposing `PosPlayer t` into its three constructors. -/
def posPlayerEquiv (t : Nat) :
    (Unit ⊕ (Addr t × ((Fin 6 × Fin 5) ⊕ (Fin 6 × Fin 9 × Fin 6)))) ≃ PosPlayer t where
  toFun
    | Sum.inl _ => .roof
    | Sum.inr ⟨a, Sum.inl ⟨q, r⟩⟩ => .chord a q r
    | Sum.inr ⟨a, Sum.inr ⟨q, seg, sub⟩⟩ => .floor a q seg sub
  invFun
    | .roof => Sum.inl ()
    | .chord a q r => Sum.inr ⟨a, Sum.inl ⟨q, r⟩⟩
    | .floor a q seg sub => Sum.inr ⟨a, Sum.inr ⟨q, seg, sub⟩⟩
  left_inv := by rintro (_ | ⟨a, ⟨q, r⟩ | ⟨q, seg, sub⟩⟩) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

instance instFintypePosPlayer (t : Nat) : Fintype (PosPlayer t) :=
  Fintype.ofEquiv _ (posPlayerEquiv t)

/-- Source terminal of player `p`. -/
def playerSrc {t : Nat} : PosPlayer t → PosVertex t
  | .roof => .rootL
  | .chord addr q r => gadgetVert addr q (chordS r)
  | .floor addr q seg sub => subVert addr q seg sub.castSucc

/-- Destination terminal of player `p`. -/
def playerDst {t : Nat} : PosPlayer t → PosVertex t
  | .roof => .rootR
  | .chord addr q r => gadgetVert addr q (chordT r)
  | .floor addr q seg sub => subVert addr q seg sub.succ

lemma playerSrc_ne_playerDst {t : Nat} (p : PosPlayer t) : playerSrc p ≠ playerDst p := by
  cases p with
  | roof => simp [playerSrc, playerDst]
  | chord addr q r =>
    intro h
    have heq := gadgetVert_injective addr q h
    revert heq
    fin_cases r <;> decide
  | floor addr q seg sub =>
    exact subVert_castSucc_ne_succ addr q seg sub

/-- The direct edge `s(playerSrc p, playerDst p)` associated to player `p`. -/
def directEdge {t : Nat} (p : PosPlayer t) : Sym2 (PosVertex t) :=
  s(playerSrc p, playerDst p)

private def decodeChordIdx (m : Fin 8) : Fin 5 :=
  if m.1 = 2 then 0
  else if m.1 = 0 ∨ m.1 = 4 then 1
  else if m.1 = 1 ∨ m.1 = 6 then 2
  else if m.1 = 3 ∨ m.1 = 7 then 3
  else 4

private def decodePair {t : Nat} (u v : PosVertex t) : Option (PosPlayer t) :=
  let md := max (vertexDepth u) (vertexDepth v)
  if md = 0 then some .roof
  else
    match u, v with
    | .subIntV a₁ q₁ seg₁ s₁, .subIntV a₂ q₂ seg₂ s₂ =>
      if a₁.1.1 + 1 = md ∧ a₂.1.1 + 1 = md then
        some (.floor a₁ q₁ seg₁ ⟨min s₁.1 s₂.1 + 1, by omega⟩)
      else if a₁.1.1 + 1 = md then
        some (.floor a₁ q₁ seg₁ (if s₁.1 = 0 then 0 else 5))
      else
        some (.floor a₂ q₂ seg₂ (if s₂.1 = 0 then 0 else 5))
    | .subIntV a₁ q₁ seg₁ s₁, w =>
      if a₁.1.1 + 1 = md then
        some (.floor a₁ q₁ seg₁ (if s₁.1 = 0 then 0 else 5))
      else
        match w with
        | .mainIntV a₂ q₂ m₂ => some (.chord a₂ q₂ (decodeChordIdx m₂))
        | _ => none
    | w, .subIntV a₂ q₂ seg₂ s₂ =>
      if a₂.1.1 + 1 = md then
        some (.floor a₂ q₂ seg₂ (if s₂.1 = 0 then 0 else 5))
      else
        match w with
        | .mainIntV a₁ q₁ m₁ => some (.chord a₁ q₁ (decodeChordIdx m₁))
        | _ => none
    | .mainIntV a₁ q₁ m₁, .mainIntV a₂ q₂ m₂ =>
      if a₁.1.1 + 1 = md ∧ a₂.1.1 + 1 = md then
        some (.chord a₁ q₁ (decodeChordIdx (if m₁.1 ≤ m₂.1 then m₁ else m₂)))
      else if a₁.1.1 + 1 = md then
        some (.chord a₁ q₁ (decodeChordIdx m₁))
      else
        some (.chord a₂ q₂ (decodeChordIdx m₂))
    | .mainIntV a₁ q₁ m₁, _ =>
      some (.chord a₁ q₁ (decodeChordIdx m₁))
    | _, .mainIntV a₂ q₂ m₂ =>
      some (.chord a₂ q₂ (decodeChordIdx m₂))
    | _, _ => none

private lemma decodePair_chord_left {t : Nat} (addr : Addr t) (q : Fin 6) (i : Fin 7)
    (m : Fin 8) (r : Fin 5) (hidx : decodeChordIdx m = r) :
    decodePair (gadgetChain addr i) (.mainIntV addr q m) = some (.chord addr q r) ∧
    decodePair (.mainIntV addr q m) (gadgetChain addr i) = some (.chord addr q r) := by
  have hdep := vertexDepth_gadgetChain_le addr i
  cases hgc : gadgetChain addr i with
  | rootL | rootR =>
    simp [decodePair, hidx]
  | joinV a' q' =>
    rw [hgc] at hdep; simp at hdep
    have h1 : max (a'.1.1 + 1) (addr.1.1 + 1) = addr.1.1 + 1 := by omega
    have h2 : max (addr.1.1 + 1) (a'.1.1 + 1) = addr.1.1 + 1 := by omega
    simp [decodePair, h1, h2, hidx]
  | mainIntV a' q' m' =>
    rw [hgc] at hdep; simp at hdep
    have hne : a'.1.1 ≠ addr.1.1 := fun heq ↦
      gadgetChain_ne_mainIntV_ge addr a' (by omega) i q' m' hgc
    have h1 : max (a'.1.1 + 1) (addr.1.1 + 1) = addr.1.1 + 1 := by omega
    have h2 : max (addr.1.1 + 1) (a'.1.1 + 1) = addr.1.1 + 1 := by omega
    simp [decodePair, h1, h2, hne, hidx]
  | subIntV a' q' seg' s' =>
    rw [hgc] at hdep; simp at hdep
    have hne : a'.1.1 ≠ addr.1.1 := fun heq ↦
      gadgetChain_ne_subIntV_ge addr a' (by omega) i q' seg' s' hgc
    have h1 : max (a'.1.1 + 1) (addr.1.1 + 1) = addr.1.1 + 1 := by omega
    have h2 : max (addr.1.1 + 1) (a'.1.1 + 1) = addr.1.1 + 1 := by omega
    simp [decodePair, h1, h2, hne, hidx]

private lemma decodePair_floor_end {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 9)
    (u : Fin 10) (s : Fin 5) :
    decodePair (gadgetVert addr q u) (.subIntV addr q seg s) =
      some (.floor addr q seg (if s.1 = 0 then 0 else 5)) ∧
    decodePair (.subIntV addr q seg s) (gadgetVert addr q u) =
      some (.floor addr q seg (if s.1 = 0 then 0 else 5)) := by
  have hdep := vertexDepth_gadgetVert_le addr q u
  cases hgv : gadgetVert addr q u with
  | rootL | rootR =>
    simp [decodePair]
  | joinV a' q' | mainIntV a' q' _ =>
    rw [hgv] at hdep; simp at hdep
    have h1 : max (a'.1.1 + 1) (addr.1.1 + 1) = addr.1.1 + 1 := by omega
    have h2 : max (addr.1.1 + 1) (a'.1.1 + 1) = addr.1.1 + 1 := by omega
    simp [decodePair, h1, h2]
  | subIntV a' q' seg' s' =>
    rw [hgv] at hdep; simp at hdep
    have hne : a'.1.1 ≠ addr.1.1 := fun heq ↦
      gadgetVert_ne_subIntV_ge addr a' (by omega) q q' u seg' s' hgv
    have h1 : max (a'.1.1 + 1) (addr.1.1 + 1) = addr.1.1 + 1 := by omega
    have h2 : max (addr.1.1 + 1) (a'.1.1 + 1) = addr.1.1 + 1 := by omega
    simp [decodePair, h1, h2, hne]

private lemma decodePair_player {t : Nat} (p : PosPlayer t) :
    decodePair (playerSrc p) (playerDst p) = some p ∧
    decodePair (playerDst p) (playerSrc p) = some p := by
  cases p with
  | roof => exact ⟨rfl, rfl⟩
  | chord addr q r =>
    fin_cases r
    · exact decodePair_chord_left addr q q.castSucc 2 0 (by decide)
    · exact ⟨by simp [playerSrc, playerDst, chordS, chordT, gadgetVert, gadgetVertAt, decodePair, decodeChordIdx],
        by simp [playerSrc, playerDst, chordS, chordT, gadgetVert, gadgetVertAt, decodePair, decodeChordIdx]⟩
    · exact ⟨by simp [playerSrc, playerDst, chordS, chordT, gadgetVert, gadgetVertAt, decodePair, decodeChordIdx],
        by simp [playerSrc, playerDst, chordS, chordT, gadgetVert, gadgetVertAt, decodePair, decodeChordIdx]⟩
    · exact ⟨by simp [playerSrc, playerDst, chordS, chordT, gadgetVert, gadgetVertAt, decodePair, decodeChordIdx],
        by simp [playerSrc, playerDst, chordS, chordT, gadgetVert, gadgetVertAt, decodePair, decodeChordIdx]⟩
    · have h := decodePair_chord_left addr q q.succ 5 4 (by decide)
      exact ⟨h.2, h.1⟩
  | floor addr q seg sub =>
    fin_cases sub
    · exact decodePair_floor_end addr q seg seg.castSucc 0
    · exact ⟨by simp [playerSrc, playerDst, subVert, subVertAt, decodePair],
        by simp [playerSrc, playerDst, subVert, subVertAt, decodePair]⟩
    · exact ⟨by simp [playerSrc, playerDst, subVert, subVertAt, decodePair],
        by simp [playerSrc, playerDst, subVert, subVertAt, decodePair]⟩
    · exact ⟨by simp [playerSrc, playerDst, subVert, subVertAt, decodePair],
        by simp [playerSrc, playerDst, subVert, subVertAt, decodePair]⟩
    · exact ⟨by simp [playerSrc, playerDst, subVert, subVertAt, decodePair],
        by simp [playerSrc, playerDst, subVert, subVertAt, decodePair]⟩
    · have h := decodePair_floor_end addr q seg seg.succ 4
      exact ⟨h.2, h.1⟩

/-- Every player has a distinct direct edge in `Sym2 (PosVertex t)`. -/
theorem directEdge_injective {t : Nat} : Function.Injective (directEdge (t := t)) := by
  intro p₁ p₂ h
  unfold directEdge at h
  rcases Sym2.eq_iff.mp h with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · have h1 := (decodePair_player p₁).1
    rw [hs, hd, (decodePair_player p₂).1] at h1
    exact (Option.some.inj h1).symm
  · have h1 := (decodePair_player p₁).1
    rw [hs, hd, (decodePair_player p₂).2] at h1
    exact (Option.some.inj h1).symm

/-! ## Block Scales, Edge Costs, and the `ShapleyNetworkGame` Instance -/

noncomputable def blockScaleAux (ε : ℝ) : (d : Nat) → (Fin d → BlockStep) → ℝ
  | 0, _ => 1
  | d + 1, f =>
    let (_, seg, _) := f (Fin.last d)
    blockScaleAux ε d (Fin.init f) * (xParam ε seg.1 / (alphaParam ε * 36))

noncomputable def blockScale {t : Nat} (ε : ℝ) (addr : Addr t) : ℝ :=
  blockScaleAux ε addr.1.1 addr.2

lemma blockScale_child {t : Nat} (ε : ℝ) (addr : Addr t) (h : addr.1.1 + 1 < t)
    (q : Fin 6) (seg : Fin 9) (sub : Fin 6) :
    blockScale ε (childAddr addr h (q, seg, sub)) =
      blockScale ε addr * (xParam ε seg.1 / (alphaParam ε * 36)) := by
  simp [blockScale, childAddr, blockScaleAux, Fin.init_snoc, Fin.snoc_last]

lemma blockScale_pos {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (addr : Addr t) :
    0 < blockScale ε addr := by
  rcases addr with ⟨⟨d, hd⟩, f⟩
  unfold blockScale
  dsimp only
  induction d with
  | zero =>
    simp [blockScaleAux]
  | succ d ih =>
    have hd' : d < t := Nat.lt_of_succ_lt hd
    have hprev := ih hd' (Fin.init f)
    rcases hlast : f (Fin.last d) with ⟨q, seg, sub⟩
    dsimp only [blockScaleAux]
    rw [hlast]
    have hx : 0 < xParam ε seg.1 := xParam_pos h0 h1 (by omega)
    have ha : 0 < alphaParam ε := alphaParam_pos h0 h1
    positivity

lemma sum_blockScaleAux {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (d : Nat) :
    ∑ f : Fin d → BlockStep, blockScaleAux ε d f = ((alphaParam ε)⁻¹) ^ d := by
  have ha_ne : alphaParam ε ≠ 0 := (alphaParam_pos h0 h1).ne'
  induction d with
  | zero =>
    simp [blockScaleAux]
  | succ d ih =>
    let eqv : (Fin (d + 1) → BlockStep) ≃ (Fin d → BlockStep) × BlockStep :=
      { toFun := fun f ↦ (Fin.init f, f (Fin.last d))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun f ↦ Fin.snoc_init_self f
        right_inv := fun ⟨f, s⟩ ↦ by simp [Fin.init_snoc, Fin.snoc_last] }
    rw [Fintype.sum_equiv eqv _ (fun p ↦ blockScaleAux ε d p.1 *
      (xParam ε p.2.2.1.1 / (alphaParam ε * 36))) (by
        intro f; dsimp only [eqv, blockScaleAux]; rfl)]
    rw [Fintype.sum_prod_type]
    have hstep :
        ∑ s : BlockStep, (xParam ε s.2.1.1 / (alphaParam ε * 36)) = (alphaParam ε)⁻¹ := by
      simp_rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
      have hfl : ∑ seg : Fin 9, xParam ε seg.1 = 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun m ↦ xParam ε m) 9]
        exact sum_floor_xParam ε
      have hseg_sum :
          (6 : ℝ) * ∑ seg : Fin 9, (6 : ℝ) * (xParam ε seg.1 / (alphaParam ε * 36)) =
            (36 / (alphaParam ε * 36)) * ∑ seg : Fin 9, xParam ε seg.1 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro seg _; ring
      rw [hseg_sum, hfl]
      field_simp [ha_ne]
    have hpull :
        (∑ x : Fin d → BlockStep,
          ∑ y : BlockStep, blockScaleAux ε d x * (xParam ε y.2.1.1 / (alphaParam ε * 36))) =
        (∑ x : Fin d → BlockStep, blockScaleAux ε d x) *
          ∑ y : BlockStep, (xParam ε y.2.1.1 / (alphaParam ε * 36)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum]
    rw [hpull, ih, hstep, pow_succ]

noncomputable def playerEdgeCost {t : Nat} (ε : ℝ) : PosPlayer t → ℝ
  | .roof => 1
  | .chord addr _ r => blockScale ε addr * (xParam ε (9 + r.1) / (alphaParam ε * 6))
  | .floor addr _ seg _ => blockScale ε addr * (xParam ε seg.1 / (alphaParam ε * 36))

lemma playerEdgeCost_pos {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (p : PosPlayer t) :
    0 < playerEdgeCost ε p := by
  cases p with
  | roof => simp [playerEdgeCost]
  | chord addr q r =>
    dsimp only [playerEdgeCost]
    have hb := blockScale_pos h0 h1 addr
    have hx := xParam_pos h0 h1 (e := 9 + r.1) (by omega)
    have ha := alphaParam_pos h0 h1
    positivity
  | floor addr q seg sub =>
    dsimp only [playerEdgeCost]
    have hb := blockScale_pos h0 h1 addr
    have hx := xParam_pos h0 h1 (e := seg.1) (by omega)
    have ha := alphaParam_pos h0 h1
    positivity

def posGraph (t : Nat) : SimpleGraph (PosVertex t) :=
  SimpleGraph.fromEdgeSet (Set.range (directEdge (t := t)))

lemma posGraph_adj_directEdge {t : Nat} (p : PosPlayer t) :
    (posGraph t).Adj (playerSrc p) (playerDst p) := by
  rw [posGraph, fromEdgeSet_adj]
  exact ⟨⟨p, rfl⟩, playerSrc_ne_playerDst p⟩

lemma posGraph_adj_iff {t : Nat} {u v : PosVertex t} :
    (posGraph t).Adj u v ↔ ∃ p : PosPlayer t, s(u, v) = directEdge p := by
  rw [posGraph, fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨p, hp⟩, _⟩
    exact ⟨p, hp.symm⟩
  · rintro ⟨p, hp⟩
    refine ⟨⟨p, hp.symm⟩, ?_⟩
    intro huv
    subst huv
    unfold directEdge at hp
    rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact playerSrc_ne_playerDst p (h1.symm.trans h2)
    · exact playerSrc_ne_playerDst p (h2.symm.trans h1)

/-- The depth-`t` recursive undirected Shapley network design game at convex parameter `ε ∈ (0, 1]`. -/
noncomputable def posGame (t : Nat) (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) :
    ShapleyNetworkGame (PosVertex t) (PosPlayer t) where
  graph := posGraph t
  cost := fun e ↦ ∑ p ∈ univ.filter (fun p : PosPlayer t ↦ directEdge p = e), playerEdgeCost ε p
  cost_nonneg := fun _ ↦ sum_nonneg fun p _ ↦ (playerEdgeCost_pos h0 h1 p).le
  src := playerSrc
  dst := playerDst
  reachable := fun p ↦ (posGraph_adj_directEdge p).reachable

@[simp]
lemma posGame_cost_directEdge {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (p : PosPlayer t) :
    (posGame t ε h0 h1).cost (directEdge p) = playerEdgeCost ε p := by
  dsimp only [posGame]
  have hfilt : univ.filter (fun q : PosPlayer t ↦ directEdge q = directEdge p) = {p} := by
    ext q
    simp [directEdge_injective.eq_iff]
  rw [hfilt, sum_singleton]

lemma posGame_cost_pos {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    ∀ e ∈ (posGame t ε h0 h1).graph.edgeSet, 0 < (posGame t ε h0 h1).cost e := by
  intro e he
  dsimp only [posGame] at he
  rw [posGraph, edgeSet_fromEdgeSet] at he
  rcases he.1 with ⟨p, rfl⟩
  rw [posGame_cost_directEdge h0 h1 p]
  exact playerEdgeCost_pos h0 h1 p

/-! ## Subtree Addresses and Two-Terminal Interior Regions -/

def IsSubAddr {t : Nat} (anc desc : Addr t) : Prop :=
  ∃ hle : anc.1.1 ≤ desc.1.1,
    ∀ i : Fin anc.1.1, desc.2 ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩ = anc.2 i

instance instDecidableIsSubAddr {t : Nat} (anc desc : Addr t) :
    Decidable (IsSubAddr anc desc) := by
  unfold IsSubAddr
  infer_instance

def IsUnderStep {t : Nat} (anc : Addr t) (step : BlockStep) (desc : Addr t) : Prop :=
  ∃ hlt : anc.1.1 < desc.1.1,
    (∀ i : Fin anc.1.1, desc.2 ⟨i.1, Nat.lt_trans i.2 hlt⟩ = anc.2 i) ∧
    desc.2 ⟨anc.1.1, hlt⟩ = step

instance instDecidableIsUnderStep {t : Nat} (anc : Addr t) (step : BlockStep) (desc : Addr t) :
    Decidable (IsUnderStep anc step desc) := by
  unfold IsUnderStep
  infer_instance

lemma isSubAddr_refl {t : Nat} (a : Addr t) : IsSubAddr a a :=
  ⟨le_refl _, fun _ ↦ rfl⟩

lemma isSubAddr_trans {t : Nat} {a b c : Addr t} (hab : IsSubAddr a b) (hbc : IsSubAddr b c) :
    IsSubAddr a c := by
  rcases hab with ⟨h1, hf1⟩
  rcases hbc with ⟨h2, hf2⟩
  refine ⟨le_trans h1 h2, fun i ↦ ?_⟩
  exact (hf2 ⟨i.1, Nat.lt_of_lt_of_le i.2 h1⟩).trans (hf1 i)

lemma isSubAddr_iff_eq_or_underStep {t : Nat} (anc desc : Addr t) :
    IsSubAddr anc desc ↔ anc = desc ∨ ∃ step : BlockStep, IsUnderStep anc step desc := by
  constructor
  · rintro ⟨hle, hpre⟩
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · left
      rcases anc with ⟨⟨da, hda⟩, fa⟩
      rcases desc with ⟨⟨dd, hdd⟩, fd⟩
      dsimp only at heq hpre
      subst heq
      congr
      funext i
      exact (hpre i).symm
    · right
      exact ⟨desc.2 ⟨anc.1.1, hlt⟩, hlt, hpre, rfl⟩
  · rintro (rfl | ⟨step, hlt, hpre, _⟩)
    · exact isSubAddr_refl anc
    · exact ⟨Nat.le_of_lt hlt, hpre⟩

lemma isUnderStep_iff_childAddr {t : Nat} (anc : Addr t) (h : anc.1.1 + 1 < t)
    (step : BlockStep) (desc : Addr t) :
    IsUnderStep anc step desc ↔ IsSubAddr (childAddr anc h step) desc := by
  constructor
  · rintro ⟨hlt, hpre, hstep⟩
    refine ⟨hlt, fun i ↦ ?_⟩
    dsimp only [childAddr] at i ⊢
    by_cases hi : i.1 < anc.1.1
    · have hi_eq : i = (⟨i.1, hi⟩ : Fin anc.1.1).castSucc := Fin.ext rfl
      rw [hi_eq, Fin.snoc_castSucc (α := fun _ ↦ BlockStep)]
      exact hpre ⟨i.1, hi⟩
    · have hi_eq : i.1 = anc.1.1 := by omega
      have hfin : i = Fin.last anc.1.1 := Fin.ext hi_eq
      rw [hfin, Fin.snoc_last (α := fun _ ↦ BlockStep)]
      have hidx : (⟨(Fin.last anc.1.1).1, Nat.lt_of_lt_of_le (Fin.last anc.1.1).2 hlt⟩ : Fin desc.1.1) =
          ⟨anc.1.1, hlt⟩ := Fin.ext rfl
      rw [hidx]
      exact hstep
  · rintro ⟨hle, hpre⟩
    dsimp only [childAddr] at hle hpre
    refine ⟨hle, fun i ↦ ?_, ?_⟩
    · have h1 := hpre i.castSucc
      rw [Fin.snoc_castSucc (α := fun _ ↦ BlockStep)] at h1
      exact h1
    · have h2 := hpre (Fin.last anc.1.1)
      rw [Fin.snoc_last (α := fun _ ↦ BlockStep)] at h2
      exact h2

lemma isUnderStep_unique {t : Nat} {anc desc : Addr t} {s₁ s₂ : BlockStep}
    (h1 : IsUnderStep anc s₁ desc) (h2 : IsUnderStep anc s₂ desc) :
    s₁ = s₂ := by
  rcases h1 with ⟨_, _, e1⟩
  rcases h2 with ⟨_, _, e2⟩
  exact e1.symm.trans e2

def inBlockInt {t : Nat} (addr : Addr t) : PosVertex t → Prop
  | .rootL | .rootR => False
  | .joinV a _ | .mainIntV a _ _ | .subIntV a _ _ _ => IsSubAddr addr a

instance instDecidableInBlockInt {t : Nat} (addr : Addr t) (v : PosVertex t) :
    Decidable (inBlockInt addr v) := by
  cases v <;> unfold inBlockInt <;> infer_instance

def inGadgetInt {t : Nat} (addr : Addr t) (q : Fin 6) : PosVertex t → Prop
  | .rootL | .rootR => False
  | .joinV a _ => ∃ seg : Fin 9, ∃ sub : Fin 6, IsUnderStep addr (q, seg, sub) a
  | .mainIntV a q' _ | .subIntV a q' _ _ =>
    (a = addr ∧ q' = q) ∨ ∃ seg : Fin 9, ∃ sub : Fin 6, IsUnderStep addr (q, seg, sub) a

instance instDecidableInGadgetInt {t : Nat} (addr : Addr t) (q : Fin 6) (v : PosVertex t) :
    Decidable (inGadgetInt addr q v) := by
  cases v <;> unfold inGadgetInt <;> infer_instance

def inSegInt {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 9) : PosVertex t → Prop
  | .rootL | .rootR => False
  | .joinV a _ | .mainIntV a _ _ => ∃ sub : Fin 6, IsUnderStep addr (q, seg, sub) a
  | .subIntV a q' seg' _ =>
    (a = addr ∧ q' = q ∧ seg' = seg) ∨ ∃ sub : Fin 6, IsUnderStep addr (q, seg, sub) a

instance instDecidableInSegInt {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 9)
    (v : PosVertex t) : Decidable (inSegInt addr q seg v) := by
  cases v <;> unfold inSegInt <;> infer_instance

/-- Strictly interior vertices of block `addr`. -/
def blockIntV {t : Nat} (addr : Addr t) : Finset (PosVertex t) :=
  univ.filter (inBlockInt addr)

/-- Strictly interior vertices of gadget `(addr, q)`. -/
def gadgetIntV {t : Nat} (addr : Addr t) (q : Fin 6) : Finset (PosVertex t) :=
  univ.filter (inGadgetInt addr q)

/-- Strictly interior vertices of subdivided floor segment `(addr, q, seg)`. -/
def segIntV {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 9) : Finset (PosVertex t) :=
  univ.filter (inSegInt addr q seg)

/-- Strictly interior vertices of the child under-block below floor sub-edge `(addr, q, seg, sub)`
(empty at depth `t - 1`). -/
def subCellIntV {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 9) (sub : Fin 6) :
    Finset (PosVertex t) :=
  if h : addr.1.1 + 1 < t then blockIntV (childAddr addr h (q, seg, sub)) else ∅

lemma vertexDepth_ge_of_mem_blockIntV {t : Nat} {addr : Addr t} {v : PosVertex t}
    (hv : v ∈ blockIntV addr) : addr.1.1 + 1 ≤ vertexDepth v := by
  rw [blockIntV, mem_filter] at hv
  cases v with
  | rootL | rootR => exact False.elim hv.2
  | joinV a _ | mainIntV a _ _ | subIntV a _ _ _ =>
    rcases hv.2 with ⟨hle, _⟩
    simp only [vertexDepth]
    omega

lemma blockEndL_notMem_blockIntV {t : Nat} (addr : Addr t) :
    blockEndL addr ∉ blockIntV addr := by
  intro hmem
  have h1 := vertexDepth_ge_of_mem_blockIntV hmem
  have h2 := (vertexDepth_blockEnds_le addr).1
  omega

lemma blockEndR_notMem_blockIntV {t : Nat} (addr : Addr t) :
    blockEndR addr ∉ blockIntV addr := by
  intro hmem
  have h1 := vertexDepth_ge_of_mem_blockIntV hmem
  have h2 := (vertexDepth_blockEnds_le addr).2
  omega

lemma gadgetIntV_subset_blockIntV {t : Nat} (addr : Addr t) (q : Fin 6) :
    gadgetIntV addr q ⊆ blockIntV addr := by
  intro v hv
  rw [gadgetIntV, mem_filter] at hv
  rw [blockIntV, mem_filter]
  refine ⟨mem_univ v, ?_⟩
  cases v with
  | rootL | rootR => exact False.elim hv.2
  | joinV a _ =>
    rcases hv.2 with ⟨seg, sub, hu⟩
    exact (isSubAddr_iff_eq_or_underStep addr a).mpr (Or.inr ⟨(q, seg, sub), hu⟩)
  | mainIntV a _ _ =>
    rcases hv.2 with ⟨rfl, _⟩ | ⟨seg, sub, hu⟩
    · exact isSubAddr_refl a
    · exact (isSubAddr_iff_eq_or_underStep addr a).mpr (Or.inr ⟨(q, seg, sub), hu⟩)
  | subIntV a _ _ _ =>
    rcases hv.2 with ⟨rfl, _⟩ | ⟨seg, sub, hu⟩
    · exact isSubAddr_refl a
    · exact (isSubAddr_iff_eq_or_underStep addr a).mpr (Or.inr ⟨(q, seg, sub), hu⟩)

lemma segIntV_subset_gadgetIntV {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 9) :
    segIntV addr q seg ⊆ gadgetIntV addr q := by
  intro v hv
  rw [segIntV, mem_filter] at hv
  rw [gadgetIntV, mem_filter]
  refine ⟨mem_univ v, ?_⟩
  cases v with
  | rootL | rootR => exact False.elim hv.2
  | joinV a _ =>
    rcases hv.2 with ⟨sub, hu⟩; exact ⟨seg, sub, hu⟩
  | mainIntV a _ _ =>
    rcases hv.2 with ⟨sub, hu⟩; exact Or.inr ⟨seg, sub, hu⟩
  | subIntV a _ _ _ =>
    rcases hv.2 with ⟨rfl, rfl, _⟩ | ⟨sub, hu⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨seg, sub, hu⟩

lemma subCellIntV_subset_segIntV {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 9)
    (sub : Fin 6) :
    subCellIntV addr q seg sub ⊆ segIntV addr q seg := by
  unfold subCellIntV
  split_ifs with h
  · intro v hv
    rw [blockIntV, mem_filter] at hv
    rw [segIntV, mem_filter]
    refine ⟨mem_univ v, ?_⟩
    cases v with
    | rootL | rootR => exact False.elim hv.2
    | joinV a _ =>
      exact ⟨sub, (isUnderStep_iff_childAddr addr h (q, seg, sub) a).mpr hv.2⟩
    | mainIntV a _ _ =>
      exact ⟨sub, (isUnderStep_iff_childAddr addr h (q, seg, sub) a).mpr hv.2⟩
    | subIntV a _ _ _ =>
      exact Or.inr ⟨sub, (isUnderStep_iff_childAddr addr h (q, seg, sub) a).mpr hv.2⟩
  · exact empty_subset _

lemma gadgetChain_notMem_gadgetIntV {t : Nat} (addr : Addr t) (i : Fin 7) (q : Fin 6) :
    gadgetChain addr i ∉ gadgetIntV addr q := by
  intro hmem
  rw [gadgetChain_eq_ite] at hmem
  split_ifs at hmem
  · exact blockEndL_notMem_blockIntV addr (gadgetIntV_subset_blockIntV addr q hmem)
  · exact blockEndR_notMem_blockIntV addr (gadgetIntV_subset_blockIntV addr q hmem)
  · rw [gadgetIntV, mem_filter] at hmem
    rcases hmem.2 with ⟨_, _, hlt, _⟩
    omega

lemma gadgetVert_notMem_segIntV {t : Nat} (addr : Addr t) (q q' : Fin 6) (u : Fin 10)
    (seg' : Fin 9) :
    gadgetVert addr q u ∉ segIntV addr q' seg' := by
  have hdep := vertexDepth_gadgetVert_le addr q u
  rw [segIntV, mem_filter]
  rintro ⟨_, hmem⟩
  cases hv : gadgetVert addr q u with
  | rootL | rootR =>
    rw [hv] at hmem
    exact hmem
  | joinV a _ | mainIntV a _ _ =>
    rw [hv] at hmem hdep
    rcases hmem with ⟨_, hlt, _⟩
    simp only [vertexDepth] at hdep
    omega
  | subIntV a q'' seg'' s'' =>
    have hge : addr.1.1 ≤ a.1.1 := by
      rw [hv] at hmem
      rcases hmem with ⟨rfl, _⟩ | ⟨_, hlt, _⟩
      · exact le_refl _
      · omega
    exact gadgetVert_ne_subIntV_ge addr a hge q q'' u seg'' s'' hv

lemma gadgetIntV_disjoint {t : Nat} (addr : Addr t) {q₁ q₂ : Fin 6} (hne : q₁ ≠ q₂) :
    Disjoint (gadgetIntV addr q₁) (gadgetIntV addr q₂) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [gadgetIntV, mem_filter] at hv1 hv2
  cases v with
  | rootL | rootR => exact False.elim hv1.2
  | joinV a _ =>
    rcases hv1.2 with ⟨s1, b1, h1⟩
    rcases hv2.2 with ⟨s2, b2, h2⟩
    exact hne (Prod.mk.inj (isUnderStep_unique h1 h2)).1
  | mainIntV a q' _ =>
    rcases hv1.2 with ⟨heq1, hq1⟩ | ⟨s1, b1, h1⟩ <;>
    rcases hv2.2 with ⟨heq2, hq2⟩ | ⟨s2, b2, h2⟩
    · exact hne (hq1.symm.trans hq2)
    · rcases h2 with ⟨hlt, _⟩; rw [heq1] at hlt; omega
    · rcases h1 with ⟨hlt, _⟩; rw [heq2] at hlt; omega
    · exact hne (Prod.mk.inj (isUnderStep_unique h1 h2)).1
  | subIntV a q' _ _ =>
    rcases hv1.2 with ⟨heq1, hq1⟩ | ⟨s1, b1, h1⟩ <;>
    rcases hv2.2 with ⟨heq2, hq2⟩ | ⟨s2, b2, h2⟩
    · exact hne (hq1.symm.trans hq2)
    · rcases h2 with ⟨hlt, _⟩; rw [heq1] at hlt; omega
    · rcases h1 with ⟨hlt, _⟩; rw [heq2] at hlt; omega
    · exact hne (Prod.mk.inj (isUnderStep_unique h1 h2)).1

lemma segIntV_disjoint {t : Nat} (addr : Addr t) (q : Fin 6) {seg₁ seg₂ : Fin 9}
    (hne : seg₁ ≠ seg₂) :
    Disjoint (segIntV addr q seg₁) (segIntV addr q seg₂) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [segIntV, mem_filter] at hv1 hv2
  cases v with
  | rootL | rootR => exact False.elim hv1.2
  | joinV a _ | mainIntV a _ _ =>
    rcases hv1.2 with ⟨b1, h1⟩; rcases hv2.2 with ⟨b2, h2⟩
    exact hne (Prod.mk.inj (Prod.mk.inj (isUnderStep_unique h1 h2)).2).1
  | subIntV a q' seg' _ =>
    rcases hv1.2 with ⟨heq1, _, hs1⟩ | ⟨b1, h1⟩ <;>
    rcases hv2.2 with ⟨heq2, _, hs2⟩ | ⟨b2, h2⟩
    · exact hne (hs1.symm.trans hs2)
    · rcases h2 with ⟨hlt, _⟩; rw [heq1] at hlt; omega
    · rcases h1 with ⟨hlt, _⟩; rw [heq2] at hlt; omega
    · exact hne (Prod.mk.inj (Prod.mk.inj (isUnderStep_unique h1 h2)).2).1

lemma subCellIntV_disjoint {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 9)
    {sub₁ sub₂ : Fin 6} (hne : sub₁ ≠ sub₂) :
    Disjoint (subCellIntV addr q seg sub₁) (subCellIntV addr q seg sub₂) := by
  unfold subCellIntV
  split_ifs with h
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [blockIntV, mem_filter] at hv1 hv2
    cases v with
    | rootL | rootR => exact False.elim hv1.2
    | joinV a _ | mainIntV a _ _ | subIntV a _ _ _ =>
      have hu1 := (isUnderStep_iff_childAddr addr h (q, seg, sub₁) a).mpr hv1.2
      have hu2 := (isUnderStep_iff_childAddr addr h (q, seg, sub₂) a).mpr hv2.2
      exact hne (Prod.mk.inj (Prod.mk.inj (isUnderStep_unique hu1 hu2)).2).2
  · simp

/-- Predicate that player `p` is created inside the subtree of `addr`. -/
def IsPlayerInBlock {t : Nat} (addr : Addr t) : PosPlayer t → Prop
  | .roof => False
  | .chord a _ _ | .floor a _ _ _ => IsSubAddr addr a

instance instDecidableIsPlayerInBlock {t : Nat} (addr : Addr t) (p : PosPlayer t) :
    Decidable (IsPlayerInBlock addr p) := by
  cases p <;> unfold IsPlayerInBlock <;> infer_instance

private lemma subAddr_verts_in_block {t : Nat} {anc desc : Addr t} (hsub : IsSubAddr anc desc) :
    (blockEndL desc ∈ blockIntV anc ∨ blockEndL desc = blockEndL anc ∨
      blockEndL desc = blockEndR anc) ∧
    (blockEndR desc ∈ blockIntV anc ∨ blockEndR desc = blockEndL anc ∨
      blockEndR desc = blockEndR anc) := by
  rcases desc with ⟨⟨dd, hdd⟩, fd⟩
  induction dd with
  | zero =>
    rcases hsub with ⟨hle, _⟩
    have hanc0 : anc = ⟨⟨0, hdd⟩, fd⟩ := by
      rcases anc with ⟨⟨da, hda⟩, fa⟩
      dsimp only at hle
      have hda0 : da = 0 := by omega
      subst hda0
      congr; funext i; exact Fin.elim0 i
    subst hanc0
    exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
  | succ d ih =>
    by_cases heq : anc.1.1 = d + 1
    · have hanc_eq : anc = ⟨⟨d + 1, hdd⟩, fd⟩ := by
        rcases hsub with ⟨_, hpre⟩
        rcases anc with ⟨⟨da, hda⟩, fa⟩
        dsimp only at heq hpre
        subst heq
        congr; funext i; exact (hpre i).symm
      subst hanc_eq
      exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
    · rcases hsub with ⟨hle, hpre⟩
      dsimp only at hle
      have hd_lt : d < t := Nat.lt_of_succ_lt hdd
      let pAddr : Addr t := ⟨⟨d, hd_lt⟩, Fin.init fd⟩
      have hp_sub : IsSubAddr anc pAddr := by
        refine ⟨by dsimp only [pAddr]; omega, fun i ↦ ?_⟩
        dsimp only [pAddr, Fin.init]
        exact hpre i
      obtain ⟨hL_p, hR_p⟩ := ih hd_lt (Fin.init fd) hp_sub
      have hgc_in : ∀ i : Fin 7,
          gadgetChain pAddr i ∈ blockIntV anc ∨
            gadgetChain pAddr i = blockEndL anc ∨ gadgetChain pAddr i = blockEndR anc := by
        intro i
        rw [gadgetChain_eq_ite]
        split_ifs
        · exact hL_p
        · exact hR_p
        · left; rw [blockIntV, mem_filter]; exact ⟨mem_univ _, hp_sub⟩
      have hgv_in : ∀ (q : Fin 6) (u : Fin 10),
          gadgetVert pAddr q u ∈ blockIntV anc ∨
            gadgetVert pAddr q u = blockEndL anc ∨ gadgetVert pAddr q u = blockEndR anc := by
        intro q u
        rw [gadgetVert_eq_ite]
        split_ifs
        · exact hgc_in _
        · exact hgc_in _
        · left; rw [blockIntV, mem_filter]; exact ⟨mem_univ _, hp_sub⟩
      have hsubV : ∀ (q : Fin 6) (seg : Fin 9) (s : Fin 7),
          subVert pAddr q seg s ∈ blockIntV anc ∨
            subVert pAddr q seg s = blockEndL anc ∨ subVert pAddr q seg s = blockEndR anc := by
        intro q seg s
        rw [subVert_eq_ite]
        split_ifs
        · exact hgv_in _ _
        · exact hgv_in _ _
        · left; rw [blockIntV, mem_filter]; exact ⟨mem_univ _, hp_sub⟩
      rcases hstep : fd (Fin.last d) with ⟨q, seg, sub⟩
      have hL_eq : blockEndL ⟨⟨d + 1, hdd⟩, fd⟩ = subVert pAddr q seg sub.castSucc := by
        simp [blockEndL, blockEndsAux, pAddr, subVert, blockEndR, hstep]
      have hR_eq : blockEndR ⟨⟨d + 1, hdd⟩, fd⟩ = subVert pAddr q seg sub.succ := by
        simp [blockEndR, blockEndsAux, pAddr, subVert, blockEndL, hstep]
      rw [hL_eq, hR_eq]
      exact ⟨hsubV q seg sub.castSucc, hsubV q seg sub.succ⟩

lemma player_verts_in_block_of_subAddr {t : Nat} {anc a : Addr t} (hsub : IsSubAddr anc a) :
    (∀ (q : Fin 6) (u : Fin 10),
      gadgetVert a q u ∈ blockIntV anc ∨
        gadgetVert a q u = blockEndL anc ∨ gadgetVert a q u = blockEndR anc) ∧
    (∀ (q : Fin 6) (seg : Fin 9) (s : Fin 7),
      subVert a q seg s ∈ blockIntV anc ∨
        subVert a q seg s = blockEndL anc ∨ subVert a q seg s = blockEndR anc) := by
  obtain ⟨hL, hR⟩ := subAddr_verts_in_block hsub
  have hgc : ∀ i : Fin 7,
      gadgetChain a i ∈ blockIntV anc ∨
        gadgetChain a i = blockEndL anc ∨ gadgetChain a i = blockEndR anc := by
    intro i
    rw [gadgetChain_eq_ite]
    split_ifs
    · exact hL
    · exact hR
    · left; rw [blockIntV, mem_filter]; exact ⟨mem_univ _, hsub⟩
  have hgv : ∀ (q : Fin 6) (u : Fin 10),
      gadgetVert a q u ∈ blockIntV anc ∨
        gadgetVert a q u = blockEndL anc ∨ gadgetVert a q u = blockEndR anc := by
    intro q u
    rw [gadgetVert_eq_ite]
    split_ifs
    · exact hgc _
    · exact hgc _
    · left; rw [blockIntV, mem_filter]; exact ⟨mem_univ _, hsub⟩
  refine ⟨hgv, fun q seg s ↦ ?_⟩
  rw [subVert_eq_ite]
  split_ifs
  · exact hgv q seg.castSucc
  · exact hgv q seg.succ
  · left; rw [blockIntV, mem_filter]; exact ⟨mem_univ _, hsub⟩

private lemma isSubAddr_of_blockEnd_mem {t : Nat} (addr : Addr t) :
    ∀ (d : Nat) (a : Addr t), a.1.1 = d →
      (blockEndL a ∈ blockIntV addr → IsSubAddr addr a) ∧
      (blockEndR a ∈ blockIntV addr → IsSubAddr addr a) := by
  intro d
  induction d with
  | zero =>
    intro a hd0
    rcases a with ⟨⟨da, hda⟩, fa⟩
    dsimp only at hd0; subst hd0
    simp [blockEndL, blockEndR, blockEndsAux, blockIntV, inBlockInt]
  | succ d ih =>
    intro a hds
    rcases a with ⟨⟨da, hda⟩, fa⟩
    dsimp only at hds; subst hds
    let hd' : d < t := Nat.lt_of_succ_lt hda
    let pAddr : Addr t := ⟨⟨d, hd'⟩, Fin.init fa⟩
    obtain ⟨ihL, ihR⟩ := ih pAddr rfl
    have hp_sub : IsSubAddr pAddr ⟨⟨d + 1, hda⟩, fa⟩ := by
      refine ⟨by dsimp only [pAddr]; omega, fun i ↦ ?_⟩
      dsimp only [pAddr, Fin.init]; rfl
    have hgc : ∀ i : Fin 7, gadgetChain pAddr i ∈ blockIntV addr → IsSubAddr addr pAddr := by
      intro i hi
      rw [gadgetChain_eq_ite] at hi
      split_ifs at hi
      · exact ihL hi
      · exact ihR hi
      · rw [blockIntV, mem_filter] at hi; exact hi.2
    have hgv : ∀ (q : Fin 6) (u : Fin 10),
        gadgetVert pAddr q u ∈ blockIntV addr → IsSubAddr addr pAddr := by
      intro q u hu
      rw [gadgetVert_eq_ite] at hu
      split_ifs at hu
      · exact hgc _ hu
      · exact hgc _ hu
      · rw [blockIntV, mem_filter] at hu; exact hu.2
    have hsv : ∀ (q : Fin 6) (seg : Fin 9) (s : Fin 7),
        subVert pAddr q seg s ∈ blockIntV addr → IsSubAddr addr pAddr := by
      intro q seg s hs
      rw [subVert_eq_ite] at hs
      split_ifs at hs
      · exact hgv q _ hs
      · exact hgv q _ hs
      · rw [blockIntV, mem_filter] at hs; exact hs.2
    rcases hstep : fa (Fin.last d) with ⟨q, seg, sub⟩
    have hL_eq : blockEndL ⟨⟨d + 1, hda⟩, fa⟩ = subVert pAddr q seg sub.castSucc := by
      simp [blockEndL, blockEndsAux, pAddr, subVert, blockEndR, hstep]
    have hR_eq : blockEndR ⟨⟨d + 1, hda⟩, fa⟩ = subVert pAddr q seg sub.succ := by
      simp [blockEndR, blockEndsAux, pAddr, subVert, blockEndL, hstep]
    rw [hL_eq, hR_eq]
    exact ⟨fun h ↦ isSubAddr_trans (hsv q seg _ h) hp_sub,
      fun h ↦ isSubAddr_trans (hsv q seg _ h) hp_sub⟩

lemma isPlayerInBlock_of_endpoint_mem {t : Nat} {addr : Addr t} {p : PosPlayer t}
    (hmem : playerSrc p ∈ blockIntV addr ∨ playerDst p ∈ blockIntV addr) :
    IsPlayerInBlock addr p := by
  have hgc_chk : ∀ (a : Addr t) (i : Fin 7),
      gadgetChain a i ∈ blockIntV addr → IsSubAddr addr a := by
    intro a i hi
    rw [gadgetChain_eq_ite] at hi
    split_ifs at hi
    · exact (isSubAddr_of_blockEnd_mem addr a.1.1 a rfl).1 hi
    · exact (isSubAddr_of_blockEnd_mem addr a.1.1 a rfl).2 hi
    · rw [blockIntV, mem_filter] at hi; exact hi.2
  have hgv_chk : ∀ (a : Addr t) (q : Fin 6) (u : Fin 10),
      gadgetVert a q u ∈ blockIntV addr → IsSubAddr addr a := by
    intro a q u hu
    rw [gadgetVert_eq_ite] at hu
    split_ifs at hu
    · exact hgc_chk a _ hu
    · exact hgc_chk a _ hu
    · rw [blockIntV, mem_filter] at hu; exact hu.2
  have hsv_chk : ∀ (a : Addr t) (q : Fin 6) (seg : Fin 9) (s : Fin 7),
      subVert a q seg s ∈ blockIntV addr → IsSubAddr addr a := by
    intro a q seg s hs
    rw [subVert_eq_ite] at hs
    split_ifs at hs
    · exact hgv_chk a q _ hs
    · exact hgv_chk a q _ hs
    · rw [blockIntV, mem_filter] at hs; exact hs.2
  cases p with
  | roof =>
    rcases hmem with h | h <;> simp [playerSrc, playerDst, blockIntV, inBlockInt] at h
  | chord a q r =>
    rcases hmem with h | h <;> exact hgv_chk a q _ h
  | floor a q seg sub =>
    rcases hmem with h | h <;> exact hsv_chk a q seg _ h

/-- **Block Two-Terminal Cut Theorem** -/
theorem isTwoTerminal_blockIntV {t : Nat} (addr : Addr t) :
    IsTwoTerminal (posGraph t) (blockIntV addr) (blockEndL addr) (blockEndR addr) where
  ne := blockEndL_ne_blockEndR addr
  left_notMem := blockEndL_notMem_blockIntV addr
  right_notMem := blockEndR_notMem_blockIntV addr
  adj_subset := by
    intro x y hx hadj
    obtain ⟨p, hp⟩ := posGraph_adj_iff.mp hadj
    unfold directEdge at hp
    have hmem_p := Sym2.eq_iff.mp hp
    have hin : IsPlayerInBlock addr p := by
      rcases hmem_p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact isPlayerInBlock_of_endpoint_mem (Or.inl hx)
      · exact isPlayerInBlock_of_endpoint_mem (Or.inr hx)
    cases p with
    | roof => cases hin
    | chord a q r =>
      rcases hmem_p with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        exact (player_verts_in_block_of_subAddr hin).1 q _
    | floor a q seg sub =>
      rcases hmem_p with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        exact (player_verts_in_block_of_subAddr hin).2 q seg _

private lemma subVert_in_seg_or_ends {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 9)
    (s : Fin 7) :
    subVert addr q seg s ∈ segIntV addr q seg ∨
      subVert addr q seg s = gadgetVert addr q seg.castSucc ∨
      subVert addr q seg s = gadgetVert addr q seg.succ := by
  rw [subVert_eq_ite]
  split_ifs
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · left; rw [segIntV, mem_filter]; exact ⟨mem_univ _, Or.inl ⟨rfl, rfl, rfl⟩⟩

private lemma gadgetVert_in_gadget_or_ends {t : Nat} (addr : Addr t) (q : Fin 6) (u : Fin 10) :
    gadgetVert addr q u ∈ gadgetIntV addr q ∨
      gadgetVert addr q u = gadgetEndL addr q ∨
      gadgetVert addr q u = gadgetEndR addr q := by
  rw [gadgetVert_eq_ite]
  split_ifs
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · left; rw [gadgetIntV, mem_filter]; exact ⟨mem_univ _, Or.inl ⟨rfl, rfl⟩⟩

private lemma seg_or_ends_in_gadget_or_ends {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 9)
    {v : PosVertex t}
    (hv : v ∈ segIntV addr q seg ∨
      v = gadgetVert addr q seg.castSucc ∨ v = gadgetVert addr q seg.succ) :
    v ∈ gadgetIntV addr q ∨ v = gadgetEndL addr q ∨ v = gadgetEndR addr q := by
  rcases hv with h1 | rfl | rfl
  · exact Or.inl (segIntV_subset_gadgetIntV addr q seg h1)
  · exact gadgetVert_in_gadget_or_ends addr q seg.castSucc
  · exact gadgetVert_in_gadget_or_ends addr q seg.succ

private lemma underStep_vert_in_seg {t : Nat} {addr a : Addr t} {q₀ : Fin 6} {seg₀ : Fin 9}
    {sub₀ : Fin 6} (hu : IsUnderStep addr (q₀, seg₀, sub₀) a) (hch : addr.1.1 + 1 < t)
    {v : PosVertex t}
    (hv : v ∈ blockIntV (childAddr addr hch (q₀, seg₀, sub₀)) ∨
      v = subVert addr q₀ seg₀ sub₀.castSucc ∨ v = subVert addr q₀ seg₀ sub₀.succ) :
    v ∈ segIntV addr q₀ seg₀ ∨
      v = gadgetVert addr q₀ seg₀.castSucc ∨ v = gadgetVert addr q₀ seg₀.succ := by
  have _ := hu
  rcases hv with hv_c | rfl | rfl
  · have h1 : v ∈ subCellIntV addr q₀ seg₀ sub₀ := by simp [subCellIntV, hch, hv_c]
    exact Or.inl (subCellIntV_subset_segIntV addr q₀ seg₀ sub₀ h1)
  · exact subVert_in_seg_or_ends addr q₀ seg₀ sub₀.castSucc
  · exact subVert_in_seg_or_ends addr q₀ seg₀ sub₀.succ

/-- **Gadget Two-Terminal Cut Theorem** -/
theorem isTwoTerminal_gadgetIntV {t : Nat} (addr : Addr t) (q : Fin 6) :
    IsTwoTerminal (posGraph t) (gadgetIntV addr q) (gadgetEndL addr q) (gadgetEndR addr q) where
  ne := gadgetEndL_ne_gadgetEndR addr q
  left_notMem := gadgetChain_notMem_gadgetIntV addr q.castSucc q
  right_notMem := gadgetChain_notMem_gadgetIntV addr q.succ q
  adj_subset := by
    intro x y hx hadj
    obtain ⟨p, hp⟩ := posGraph_adj_iff.mp hadj
    have hx_blk : x ∈ blockIntV addr := gadgetIntV_subset_blockIntV addr q hx
    have hmem_p : (x = playerSrc p ∧ y = playerDst p) ∨ (x = playerDst p ∧ y = playerSrc p) :=
      Sym2.eq_iff.mp hp
    have hin : IsPlayerInBlock addr p := by
      rcases hmem_p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact isPlayerInBlock_of_endpoint_mem (Or.inl hx_blk)
      · exact isPlayerInBlock_of_endpoint_mem (Or.inr hx_blk)
    cases p with
    | roof => cases hin
    | chord a q' r' =>
      dsimp only [IsPlayerInBlock] at hin
      rcases (isSubAddr_iff_eq_or_underStep addr a).mp hin with ha_eq | ⟨⟨q₀, seg₀, sub₀⟩, hu⟩
      · have ha : a = addr := ha_eq.symm; subst a
        have hgv_q : ∀ u : Fin 10, gadgetVert addr q' u ∈ gadgetIntV addr q → q' = q := by
          intro u hu_mem
          rw [gadgetVert_eq_ite] at hu_mem
          split_ifs at hu_mem
          · exact absurd hu_mem (gadgetChain_notMem_gadgetIntV addr q'.castSucc q)
          · exact absurd hu_mem (gadgetChain_notMem_gadgetIntV addr q'.succ q)
          · rw [gadgetIntV, mem_filter] at hu_mem
            rcases hu_mem.2 with ⟨_, hq_eq⟩ | ⟨_, _, hlt, _⟩; exact hq_eq; omega
        have hqq' : q' = q := by
          rcases hmem_p with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hgv_q _ hx
        subst q'
        rcases hmem_p with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact gadgetVert_in_gadget_or_ends addr q _
      · have hch : addr.1.1 + 1 < t := by
          rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a.1.2
        have hsub_ch := (isUnderStep_iff_childAddr addr hch (q₀, seg₀, sub₀) a).mp hu
        have hboth := (player_verts_in_block_of_subAddr hsub_ch).1 q'
        rw [blockEndL_child, blockEndR_child] at hboth
        have hx_q₀ : x ∈ gadgetIntV addr q₀ ∨ x = gadgetEndL addr q₀ ∨ x = gadgetEndR addr q₀ := by
          rcases hmem_p with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
            exact seg_or_ends_in_gadget_or_ends addr q₀ seg₀ (underStep_vert_in_seg hu hch (hboth _))
        have hq₀ : q₀ = q := by
          by_contra hne
          rcases hx_q₀ with hxq₀ | hL | hR
          · exact Finset.disjoint_left.mp (gadgetIntV_disjoint addr hne) hxq₀ hx
          · rw [hL] at hx; exact gadgetChain_notMem_gadgetIntV addr q₀.castSucc q hx
          · rw [hR] at hx; exact gadgetChain_notMem_gadgetIntV addr q₀.succ q hx
        subst q₀
        rcases hmem_p with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          exact seg_or_ends_in_gadget_or_ends addr q seg₀ (underStep_vert_in_seg hu hch (hboth _))
    | floor a q' seg' sub' =>
      dsimp only [IsPlayerInBlock] at hin
      rcases (isSubAddr_iff_eq_or_underStep addr a).mp hin with ha_eq | ⟨⟨q₀, seg₀, sub₀⟩, hu⟩
      · have ha : a = addr := ha_eq.symm; subst a
        have hgv_q : ∀ u : Fin 10, gadgetVert addr q' u ∈ gadgetIntV addr q → q' = q := by
          intro u hu_mem
          rw [gadgetVert_eq_ite] at hu_mem
          split_ifs at hu_mem
          · exact absurd hu_mem (gadgetChain_notMem_gadgetIntV addr q'.castSucc q)
          · exact absurd hu_mem (gadgetChain_notMem_gadgetIntV addr q'.succ q)
          · rw [gadgetIntV, mem_filter] at hu_mem
            rcases hu_mem.2 with ⟨_, hq_eq⟩ | ⟨_, _, hlt, _⟩; exact hq_eq; omega
        have hsv_q : ∀ s : Fin 7, subVert addr q' seg' s ∈ gadgetIntV addr q → q' = q := by
          intro s hs_mem
          rw [subVert_eq_ite] at hs_mem
          split_ifs at hs_mem
          · exact hgv_q _ hs_mem
          · exact hgv_q _ hs_mem
          · rw [gadgetIntV, mem_filter] at hs_mem
            rcases hs_mem.2 with ⟨_, hq_eq⟩ | ⟨_, _, hlt, _⟩; exact hq_eq; omega
        have hqq' : q' = q := by
          rcases hmem_p with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hsv_q _ hx
        subst q'
        rcases hmem_p with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          exact seg_or_ends_in_gadget_or_ends addr q seg' (subVert_in_seg_or_ends addr q seg' _)
      · have hch : addr.1.1 + 1 < t := by
          rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a.1.2
        have hsub_ch := (isUnderStep_iff_childAddr addr hch (q₀, seg₀, sub₀) a).mp hu
        have hboth := (player_verts_in_block_of_subAddr hsub_ch).2 q' seg'
        rw [blockEndL_child, blockEndR_child] at hboth
        have hx_q₀ : x ∈ gadgetIntV addr q₀ ∨ x = gadgetEndL addr q₀ ∨ x = gadgetEndR addr q₀ := by
          rcases hmem_p with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
            exact seg_or_ends_in_gadget_or_ends addr q₀ seg₀ (underStep_vert_in_seg hu hch (hboth _))
        have hq₀ : q₀ = q := by
          by_contra hne
          rcases hx_q₀ with hxq₀ | hL | hR
          · exact Finset.disjoint_left.mp (gadgetIntV_disjoint addr hne) hxq₀ hx
          · rw [hL] at hx; exact gadgetChain_notMem_gadgetIntV addr q₀.castSucc q hx
          · rw [hR] at hx; exact gadgetChain_notMem_gadgetIntV addr q₀.succ q hx
        subst q₀
        rcases hmem_p with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          exact seg_or_ends_in_gadget_or_ends addr q seg₀ (underStep_vert_in_seg hu hch (hboth _))

/-- **Floor-Segment Two-Terminal Cut Theorem** -/
theorem isTwoTerminal_segIntV {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 9) :
    IsTwoTerminal (posGraph t) (segIntV addr q seg)
      (gadgetVert addr q seg.castSucc) (gadgetVert addr q seg.succ) where
  ne := fun h ↦ Nat.ne_of_lt (Nat.lt_succ_self seg.1)
    (congrArg Fin.val (gadgetVert_injective addr q h))
  left_notMem := gadgetVert_notMem_segIntV addr q q seg.castSucc seg
  right_notMem := gadgetVert_notMem_segIntV addr q q seg.succ seg
  adj_subset := by
    intro x y hx hadj
    obtain ⟨p, hp⟩ := posGraph_adj_iff.mp hadj
    have hx_blk : x ∈ blockIntV addr :=
      gadgetIntV_subset_blockIntV addr q (segIntV_subset_gadgetIntV addr q seg hx)
    have hmem_p : (x = playerSrc p ∧ y = playerDst p) ∨ (x = playerDst p ∧ y = playerSrc p) :=
      Sym2.eq_iff.mp hp
    have hin : IsPlayerInBlock addr p := by
      rcases hmem_p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact isPlayerInBlock_of_endpoint_mem (Or.inl hx_blk)
      · exact isPlayerInBlock_of_endpoint_mem (Or.inr hx_blk)
    cases p with
    | roof => cases hin
    | chord a q' r' =>
      dsimp only [IsPlayerInBlock] at hin
      rcases (isSubAddr_iff_eq_or_underStep addr a).mp hin with ha_eq | ⟨⟨q₀, seg₀, sub₀⟩, hu⟩
      · have ha : a = addr := ha_eq.symm; subst a
        exfalso
        rcases hmem_p with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          exact gadgetVert_notMem_segIntV addr q' q _ seg hx
      · have hch : addr.1.1 + 1 < t := by
          rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a.1.2
        have hsub_ch := (isUnderStep_iff_childAddr addr hch (q₀, seg₀, sub₀) a).mp hu
        have hboth := (player_verts_in_block_of_subAddr hsub_ch).1 q'
        rw [blockEndL_child, blockEndR_child] at hboth
        have hx_s₀ : x ∈ segIntV addr q₀ seg₀ ∨
            x = gadgetVert addr q₀ seg₀.castSucc ∨ x = gadgetVert addr q₀ seg₀.succ := by
          rcases hmem_p with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
            exact underStep_vert_in_seg hu hch (hboth _)
        have hq₀ : q₀ = q := by
          by_contra hne
          rcases hx_s₀ with hxs | hL | hR
          · exact Finset.disjoint_left.mp (gadgetIntV_disjoint addr hne)
              (segIntV_subset_gadgetIntV addr q₀ seg₀ hxs) (segIntV_subset_gadgetIntV addr q seg hx)
          · rw [hL] at hx; exact gadgetVert_notMem_segIntV addr q₀ q _ seg hx
          · rw [hR] at hx; exact gadgetVert_notMem_segIntV addr q₀ q _ seg hx
        subst q₀
        have hseg₀ : seg₀ = seg := by
          by_contra hne
          rcases hx_s₀ with hxs | hL | hR
          · exact Finset.disjoint_left.mp (segIntV_disjoint addr q hne) hxs hx
          · rw [hL] at hx; exact gadgetVert_notMem_segIntV addr q q _ seg hx
          · rw [hR] at hx; exact gadgetVert_notMem_segIntV addr q q _ seg hx
        subst seg₀
        rcases hmem_p with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          exact underStep_vert_in_seg hu hch (hboth _)
    | floor a q' seg' sub' =>
      dsimp only [IsPlayerInBlock] at hin
      rcases (isSubAddr_iff_eq_or_underStep addr a).mp hin with ha_eq | ⟨⟨q₀, seg₀, sub₀⟩, hu⟩
      · have ha : a = addr := ha_eq.symm; subst a
        have hsv : ∀ s : Fin 7,
            subVert addr q' seg' s ∈ segIntV addr q seg → q' = q ∧ seg' = seg := by
          intro s hs
          rw [subVert_eq_ite] at hs
          split_ifs at hs
          · exact absurd hs (gadgetVert_notMem_segIntV addr q' q _ seg)
          · exact absurd hs (gadgetVert_notMem_segIntV addr q' q _ seg)
          · rw [segIntV, mem_filter] at hs
            rcases hs.2 with ⟨_, hq_eq, hs_eq⟩ | ⟨_, hlt, _⟩
            · exact ⟨hq_eq, hs_eq⟩
            · omega
        have hqs : q' = q ∧ seg' = seg := by
          rcases hmem_p with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hsv _ hx
        rcases hqs with ⟨hq', hseg'⟩
        subst q'; subst seg'
        rcases hmem_p with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          exact subVert_in_seg_or_ends addr q seg _
      · have hch : addr.1.1 + 1 < t := by
          rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a.1.2
        have hsub_ch := (isUnderStep_iff_childAddr addr hch (q₀, seg₀, sub₀) a).mp hu
        have hboth := (player_verts_in_block_of_subAddr hsub_ch).2 q' seg'
        rw [blockEndL_child, blockEndR_child] at hboth
        have hx_s₀ : x ∈ segIntV addr q₀ seg₀ ∨
            x = gadgetVert addr q₀ seg₀.castSucc ∨ x = gadgetVert addr q₀ seg₀.succ := by
          rcases hmem_p with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
            exact underStep_vert_in_seg hu hch (hboth _)
        have hq₀ : q₀ = q := by
          by_contra hne
          rcases hx_s₀ with hxs | hL | hR
          · exact Finset.disjoint_left.mp (gadgetIntV_disjoint addr hne)
              (segIntV_subset_gadgetIntV addr q₀ seg₀ hxs) (segIntV_subset_gadgetIntV addr q seg hx)
          · rw [hL] at hx; exact gadgetVert_notMem_segIntV addr q₀ q _ seg hx
          · rw [hR] at hx; exact gadgetVert_notMem_segIntV addr q₀ q _ seg hx
        subst q₀
        have hseg₀ : seg₀ = seg := by
          by_contra hne
          rcases hx_s₀ with hxs | hL | hR
          · exact Finset.disjoint_left.mp (segIntV_disjoint addr q hne) hxs hx
          · rw [hL] at hx; exact gadgetVert_notMem_segIntV addr q q _ seg hx
          · rw [hR] at hx; exact gadgetVert_notMem_segIntV addr q q _ seg hx
        subst seg₀
        rcases hmem_p with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          exact underStep_vert_in_seg hu hch (hboth _)

/-! ## Total Social Cost and Bottom-Floor Spanning Upper Bound -/

theorem posGame_socialCost_of_all_direct {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (σ : (posGame t ε h0 h1).Profile)
    (hdir : ∀ p : PosPlayer t, directEdge p ∈ (posGame t ε h0 h1).pathEdgeFinset (σ p)) :
    (posGame t ε h0 h1).socialCost σ =
      1 + ∑ d ∈ Finset.range t,
        (1 + ∑ r ∈ Finset.range 5, xParam ε (9 + r)) * ((alphaParam ε)⁻¹) ^ (d + 1) := by
  classical
  let G := posGame t ε h0 h1
  have ha_ne : alphaParam ε ≠ 0 := (alphaParam_pos h0 h1).ne'
  have hfilt_eq :
      G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ e) =
        univ.image (directEdge (t := t)) := by
    ext e
    simp only [mem_filter, mem_edgeFinset, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨he, _⟩
      dsimp only [G, posGame] at he
      rw [posGraph, edgeSet_fromEdgeSet] at he
      rcases he.1 with ⟨p, rfl⟩
      exact ⟨p, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨(G.graph.mem_edgeSet).mpr (posGraph_adj_directEdge p),
        G.edgeLoad_pos_of_mem (hdir p)⟩
  change ∑ e ∈ G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ e), G.cost e = _
  rw [hfilt_eq, sum_image (fun p₁ _ p₂ _ h ↦ directEdge_injective h)]
  simp only [G, posGame_cost_directEdge h0 h1]
  rw [← Fintype.sum_equiv (posPlayerEquiv t)
    (fun x ↦ playerEdgeCost ε ((posPlayerEquiv t) x)) (playerEdgeCost ε) (fun _ ↦ rfl)]
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type]
  have hroof : playerEdgeCost ε ((posPlayerEquiv t) (Sum.inl default)) = 1 := rfl
  rw [hroof]
  congr 1
  have hper_addr :
      ∀ a : Addr t,
        (∑ y : (Fin 6 × Fin 5) ⊕ (Fin 6 × Fin 9 × Fin 6),
          playerEdgeCost ε ((posPlayerEquiv t) (Sum.inr (a, y)))) =
        blockScale ε a * ((1 + ∑ r ∈ Finset.range 5, xParam ε (9 + r)) * (alphaParam ε)⁻¹) := by
    intro a
    rw [Fintype.sum_sum_type]
    simp_rw [Fintype.sum_prod_type]
    simp only [posPlayerEquiv, Equiv.coe_fn_mk, playerEdgeCost, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have hch_sum :
        (6 : ℝ) * ∑ r : Fin 5, blockScale ε a * (xParam ε (9 + r.1) / (alphaParam ε * 6)) =
          blockScale ε a * ((∑ r ∈ Finset.range 5, xParam ε (9 + r)) * (alphaParam ε)⁻¹) := by
      rw [← Fin.sum_univ_eq_sum_range (fun r ↦ xParam ε (9 + r)) 5]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _; field_simp [ha_ne]
    have hfl_sum :
        (6 : ℝ) * ∑ seg : Fin 9, (6 : ℝ) *
            (blockScale ε a * (xParam ε seg.1 / (alphaParam ε * 36))) =
          blockScale ε a * (1 * (alphaParam ε)⁻¹) := by
      rw [← sum_floor_xParam ε, ← Fin.sum_univ_eq_sum_range (fun s ↦ xParam ε s) 9]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro seg _; field_simp [ha_ne]; ring
    rw [hch_sum, hfl_sum]
    ring
  simp_rw [hper_addr]
  rw [Fintype.sum_sigma]
  rw [← Fin.sum_univ_eq_sum_range
    (fun d ↦ (1 + ∑ r ∈ Finset.range 5, xParam ε (9 + r)) * ((alphaParam ε)⁻¹) ^ (d + 1)) t]
  apply Finset.sum_congr rfl
  intro d _
  dsimp only [blockScale]
  rw [← Finset.sum_mul, sum_blockScaleAux h0 h1 d.1, pow_succ]
  ring

theorem posGame_exists_opt_le {t : Nat} (ht : 1 ≤ t) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    ∃ σ_opt : (posGame t ε h0 h1).Profile,
      (posGame t ε h0 h1).socialCost σ_opt ≤ ((alphaParam ε)⁻¹) ^ t := by
  classical
  let G := posGame t ε h0 h1
  let botPlayers : Finset (PosPlayer t) :=
    univ.filter fun p ↦
      match p with
      | .floor addr _ _ _ => addr.1.1 = t - 1
      | _ => False
  let botEdges : Finset (Sym2 (PosVertex t)) := botPlayers.image directEdge
  let H : SimpleGraph (PosVertex t) := SimpleGraph.fromEdgeSet (botEdges : Set (Sym2 (PosVertex t)))
  have hH_le : H ≤ G.graph := by
    intro u v hadj
    rw [fromEdgeSet_adj] at hadj
    rcases mem_image.mp (Finset.mem_coe.mp hadj.1) with ⟨p, _, hp⟩
    exact posGraph_adj_iff.mpr ⟨p, hp.symm⟩
  -- Shared block chaining helper: once `H.Reachable (subVert addr q seg sub.castSucc) (subVert addr q seg sub.succ)`
  -- holds for all `q, seg, sub`, `H` connects `blockEndL addr` to `blockEndR addr` and every vertex created at `addr`.
  have hchain_from_sub :
      ∀ (addr : Addr t),
        (∀ (q : Fin 6) (seg : Fin 9) (sub : Fin 6),
          H.Reachable (subVert addr q seg sub.castSucc) (subVert addr q seg sub.succ)) →
        H.Reachable (blockEndL addr) (blockEndR addr) ∧
        (∀ q : Fin 5, H.Reachable (blockEndL addr) (.joinV addr q)) ∧
        (∀ (q : Fin 6) (m : Fin 8), H.Reachable (blockEndL addr) (.mainIntV addr q m)) ∧
        (∀ (q : Fin 6) (seg : Fin 9) (s : Fin 5),
          H.Reachable (blockEndL addr) (.subIntV addr q seg s)) := by
    intro addr hreach_sub
    have hsub_chain : ∀ (q : Fin 6) (seg : Fin 9) (k : Nat) (hk : k < 7),
        H.Reachable (subVert addr q seg 0) (subVert addr q seg ⟨k, hk⟩) := by
      intro q seg k
      induction k with
      | zero => intro _; exact Reachable.refl _
      | succ k ihk =>
        intro hk
        exact (ihk (by omega)).trans (hreach_sub q seg ⟨k, by omega⟩)
    have hseg_step : ∀ (q : Fin 6) (seg : Fin 9),
        H.Reachable (gadgetVert addr q seg.castSucc) (gadgetVert addr q seg.succ) := by
      intro q seg
      have h := hsub_chain q seg 6 (by decide)
      rw [subVert_zero, show (⟨6, by decide⟩ : Fin 7) = 6 from rfl, subVert_six] at h
      exact h
    have hgv_chain : ∀ (q : Fin 6) (k : Nat) (hk : k < 10),
        H.Reachable (gadgetVert addr q 0) (gadgetVert addr q ⟨k, hk⟩) := by
      intro q k
      induction k with
      | zero => intro _; exact Reachable.refl _
      | succ k ihk =>
        intro hk
        exact (ihk (by omega)).trans (hseg_step q ⟨k, by omega⟩)
    have hgad_step : ∀ q : Fin 6,
        H.Reachable (gadgetChain addr q.castSucc) (gadgetChain addr q.succ) := by
      intro q
      have h := hgv_chain q 9 (by decide)
      rw [gadgetVert_zero, show (⟨9, by decide⟩ : Fin 10) = 9 from rfl, gadgetVert_seven] at h
      exact h
    have hgc_chain : ∀ (k : Nat) (hk : k < 7),
        H.Reachable (gadgetChain addr 0) (gadgetChain addr ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => intro _; exact Reachable.refl _
      | succ k ihk =>
        intro hk
        exact (ihk (by omega)).trans (hgad_step ⟨k, by omega⟩)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := hgc_chain 6 (by decide)
      rw [gadgetChain_zero, show (⟨6, by decide⟩ : Fin 7) = 6 from rfl, gadgetChain_six] at h
      exact h
    · intro q
      have h := hgc_chain (q.1 + 1) (by omega)
      rw [gadgetChain_zero] at h
      have hq_eq : gadgetChain addr ⟨q.1 + 1, by omega⟩ = .joinV addr q := by
        rw [gadgetChain_eq_ite]
        have h2 : q.1 + 1 ≠ 6 := by omega
        simp [h2]
      rwa [hq_eq] at h
    · intro q m
      have h1 : H.Reachable (blockEndL addr) (gadgetVert addr q 0) := by
        have hc := hgc_chain q.1 (by omega)
        rw [gadgetChain_zero] at hc
        rw [gadgetVert_zero]
        exact hc
      have h2 := hgv_chain q (m.1 + 1) (by omega)
      have hm_eq : gadgetVert addr q ⟨m.1 + 1, by omega⟩ = .mainIntV addr q m := by
        rw [gadgetVert_eq_ite]
        have a2 : m.1 + 1 ≠ 9 := by omega
        simp [a2]
      rw [hm_eq] at h2
      exact h1.trans h2
    · intro q seg s
      have h1 : H.Reachable (blockEndL addr) (gadgetVert addr q 0) := by
        have hc := hgc_chain q.1 (by omega)
        rw [gadgetChain_zero] at hc
        rw [gadgetVert_zero]
        exact hc
      have h2 : H.Reachable (gadgetVert addr q 0) (subVert addr q seg 0) := by
        have hg := hgv_chain q seg.1 (by omega)
        rw [subVert_zero]
        exact hg
      have h3 := hsub_chain q seg (s.1 + 1) (by omega)
      have hs_eq : subVert addr q seg ⟨s.1 + 1, by omega⟩ = .subIntV addr q seg s := by
        rw [subVert_eq_ite]
        have a2 : s.1 + 1 ≠ 6 := by omega
        simp [a2]
      rw [hs_eq] at h3
      exact (h1.trans h2).trans h3
  have hblock_reach :
      ∀ (rem : Nat) (addr : Addr t), t - 1 - addr.1.1 = rem →
        H.Reachable (blockEndL addr) (blockEndR addr) ∧
        (∀ q : Fin 5, H.Reachable (blockEndL addr) (.joinV addr q)) ∧
        (∀ (q : Fin 6) (m : Fin 8), H.Reachable (blockEndL addr) (.mainIntV addr q m)) ∧
        (∀ (q : Fin 6) (seg : Fin 9) (s : Fin 5),
          H.Reachable (blockEndL addr) (.subIntV addr q seg s)) := by
    intro rem
    induction rem with
    | zero =>
      intro addr hrem
      have hbot : addr.1.1 = t - 1 := by
        have := addr.1.2; omega
      apply hchain_from_sub addr
      intro q seg sub
      apply Adj.reachable
      rw [fromEdgeSet_adj]
      refine ⟨mem_coe.mpr (mem_image.mpr ⟨.floor addr q seg sub, ?_, rfl⟩),
        subVert_castSucc_ne_succ addr q seg sub⟩
      rw [mem_filter]
      exact ⟨mem_univ _, hbot⟩
    | succ rem ih =>
      intro addr hrem
      have hch : addr.1.1 + 1 < t := by omega
      apply hchain_from_sub addr
      intro q seg sub
      have hc_rem : t - 1 - (childAddr addr hch (q, seg, sub)).1.1 = rem := by
        dsimp only [childAddr]; omega
      have hc := (ih (childAddr addr hch (q, seg, sub)) hc_rem).1
      rwa [blockEndL_child, blockEndR_child] at hc
  have hroot_to_endL : ∀ (d : Nat) (addr : Addr t), addr.1.1 = d →
      H.Reachable .rootL (blockEndL addr) := by
    intro d
    induction d with
    | zero =>
      intro addr hd0
      rcases addr with ⟨⟨da, hda⟩, fa⟩
      dsimp only at hd0
      subst hd0
      simp [blockEndL, blockEndsAux]
    | succ d ih =>
      intro addr hds
      rcases addr with ⟨⟨da, hda⟩, fa⟩
      dsimp only at hds
      subst hds
      let hd' : d < t := Nat.lt_of_succ_lt hda
      let pAddr : Addr t := ⟨⟨d, hd'⟩, Fin.init fa⟩
      have hp_root := ih pAddr rfl
      have hp_blk := hblock_reach (t - 1 - pAddr.1.1) pAddr rfl
      rcases hstep : fa (Fin.last d) with ⟨q, seg, sub⟩
      have hL_eq : blockEndL ⟨⟨d + 1, hda⟩, fa⟩ = subVert pAddr q seg sub.castSucc := by
        simp [blockEndL, blockEndsAux, pAddr, subVert, blockEndR, hstep]
      rw [hL_eq, subVert_eq_ite]
      split_ifs with hs0 hs6
      · rw [gadgetVert_eq_ite]
        split_ifs with hu0 hu7
        · rw [gadgetChain_eq_ite]
          split_ifs
          · exact hp_root
          · exact hp_root.trans hp_blk.1
          · exact hp_root.trans (hp_blk.2.1 _)
        · exfalso; simp only [Fin.val_castSucc] at hu7; omega
        · exact hp_root.trans (hp_blk.2.2.1 q _)
      · exfalso; simp only [Fin.val_castSucc] at hs6; omega
      · exact hp_root.trans (hp_blk.2.2.2 q seg _)
  have hall_reach : ∀ v : PosVertex t, H.Reachable .rootL v := by
    intro v
    cases v with
    | rootL => exact Reachable.refl _
    | rootR =>
      let topAddr : Addr t := ⟨⟨0, ht⟩, Fin.elim0⟩
      have h := (hblock_reach (t - 1 - 0) topAddr rfl).1
      simpa [topAddr, blockEndL, blockEndR, blockEndsAux] using h
    | joinV a q =>
      exact (hroot_to_endL a.1.1 a rfl).trans ((hblock_reach (t - 1 - a.1.1) a rfl).2.1 q)
    | mainIntV a q m =>
      exact (hroot_to_endL a.1.1 a rfl).trans ((hblock_reach (t - 1 - a.1.1) a rfl).2.2.1 q m)
    | subIntV a q seg s =>
      exact (hroot_to_endL a.1.1 a rfl).trans ((hblock_reach (t - 1 - a.1.1) a rfl).2.2.2 q seg s)
  have hpair_reach : ∀ p : PosPlayer t, H.Reachable (G.src p) (G.dst p) :=
    fun p ↦ (hall_reach (G.src p)).symm.trans (hall_reach (G.dst p))
  let σ_opt : G.Profile := fun p ↦
    let hex := (hpair_reach p).exists_isPath
    ⟨hex.choose.mapLe hH_le, hex.choose_spec.mapLe hH_le⟩
  refine ⟨σ_opt, ?_⟩
  have hused_sub : G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ_opt e) ⊆ botEdges := by
    intro e he
    rw [mem_filter] at he
    obtain ⟨p, hp⟩ := Finset.card_pos.mp he.2
    rw [mem_filter] at hp
    have he_map : e ∈ ((hpair_reach p).exists_isPath.choose.mapLe hH_le).edges :=
      (G.mem_pathEdgeFinset (σ_opt p) e).mp hp.2
    have he_H : e ∈ (hpair_reach p).exists_isPath.choose.edges := by
      simpa using he_map
    exact (edgeSet_fromEdgeSet _ ▸ Walk.edges_subset_edgeSet _ he_H).1
  have hsc_le : G.socialCost σ_opt ≤ ∑ e ∈ botEdges, G.cost e := by
    change ∑ e ∈ G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ_opt e), G.cost e ≤ _
    exact sum_le_sum_of_subset_of_nonneg hused_sub fun e _ _ ↦ G.cost_nonneg e
  have hbot_sum : ∑ e ∈ botEdges, G.cost e = ((alphaParam ε)⁻¹) ^ t := by
    have ha_ne : alphaParam ε ≠ 0 := (alphaParam_pos h0 h1).ne'
    dsimp only [botEdges]
    rw [sum_image (fun p₁ _ p₂ _ h ↦ directEdge_injective h)]
    simp only [G, posGame_cost_directEdge h0 h1]
    have hht : t - 1 < t := by omega
    let eqvBot : ((Fin (t - 1) → BlockStep) × Fin 6 × Fin 9 × Fin 6) ≃
        { p : PosPlayer t // p ∈ botPlayers } :=
      { toFun := fun ⟨f, q, seg, sub⟩ ↦
          ⟨.floor ⟨⟨t - 1, hht⟩, f⟩ q seg sub, by simp [botPlayers]⟩
        invFun := fun ⟨p, hp⟩ ↦
          match p, hp with
          | .roof, hp => by simp [botPlayers] at hp
          | .chord _ _ _, hp => by simp [botPlayers] at hp
          | .floor ⟨⟨d, hd⟩, f⟩ q seg sub, hp =>
            have hd_eq : d = t - 1 := by simpa [botPlayers] using hp
            (hd_eq ▸ f, q, seg, sub)
        left_inv := fun ⟨f, q, seg, sub⟩ ↦ rfl
        right_inv := by
          rintro ⟨p, hp⟩
          cases p with
          | roof => simp [botPlayers] at hp
          | chord _ _ _ => simp [botPlayers] at hp
          | floor a q seg sub =>
            rcases a with ⟨⟨d, hd⟩, f⟩
            have hd_eq : d = t - 1 := by simpa [botPlayers] using hp
            subst hd_eq
            rfl }
    rw [← sum_coe_sort botPlayers]
    rw [← Fintype.sum_equiv eqvBot
      (fun x ↦ playerEdgeCost ε (eqvBot x).1)
      (fun p ↦ playerEdgeCost ε p.1) (fun _ ↦ rfl)]
    simp_rw [Fintype.sum_prod_type]
    simp only [eqvBot, Equiv.coe_fn_mk, playerEdgeCost, blockScale, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have hper_f :
        ∀ f : Fin (t - 1) → BlockStep,
          (6 : ℝ) * ∑ seg : Fin 9, (6 : ℝ) *
              (blockScaleAux ε (t - 1) f * (xParam ε seg.1 / (alphaParam ε * 36))) =
            blockScaleAux ε (t - 1) f * (1 * (alphaParam ε)⁻¹) := by
      intro f
      rw [← sum_floor_xParam ε, ← Fin.sum_univ_eq_sum_range (fun s ↦ xParam ε s) 9]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro seg _; field_simp [ha_ne]; ring
    simp_rw [hper_f, one_mul]
    rw [← Finset.sum_mul, sum_blockScaleAux h0 h1 (t - 1), ← pow_succ]
    congr 1
    omega
  linarith


/-! # Part 5: bottom-up block induction -/


open Finset SimpleGraph

/-! ## Section 1: Edge-Region Touching Classification and Pairwise Disjointness -/

/-- Predicate that player `p` is created inside gadget `(addr, q)` (either at `(addr, q)` or in a
child subtree under one of `(addr, q)`'s floor sub-edges). -/
def IsPlayerInGadget {t : Nat} (addr : Addr t) (q : Fin 6) : PosPlayer t → Prop
  | .roof => False
  | .chord a q' _ => (a = addr ∧ q' = q) ∨ ∃ seg sub, IsUnderStep addr (q, seg, sub) a
  | .floor a q' _ _ => (a = addr ∧ q' = q) ∨ ∃ seg sub, IsUnderStep addr (q, seg, sub) a

instance instDecidableIsPlayerInGadget {t : Nat} (addr : Addr t) (q : Fin 6) (p : PosPlayer t) :
    Decidable (IsPlayerInGadget addr q p) := by
  cases p <;> unfold IsPlayerInGadget <;> infer_instance

/-- Predicate that player `p` is created inside subdivided floor segment `(addr, q, seg)`. -/
def IsPlayerInSeg {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 9) : PosPlayer t → Prop
  | .roof => False
  | .chord a _ _ => ∃ sub, IsUnderStep addr (q, seg, sub) a
  | .floor a q' seg' _ =>
    (a = addr ∧ q' = q ∧ seg' = seg) ∨ ∃ sub, IsUnderStep addr (q, seg, sub) a

instance instDecidableIsPlayerInSeg {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 9)
    (p : PosPlayer t) : Decidable (IsPlayerInSeg addr q seg p) := by
  cases p <;> unfold IsPlayerInSeg <;> infer_instance

lemma chord_has_mainIntV {t : Nat} (a : Addr t) (q : Fin 6) (r : Fin 5) :
    ∃ m : Fin 8,
      playerSrc (.chord a q r) = .mainIntV a q m ∨
      playerDst (.chord a q r) = .mainIntV a q m := by
  fin_cases r
  · exact ⟨2, Or.inr (by simp [playerDst, chordT, gadgetVert, gadgetVertAt])⟩
  · exact ⟨0, Or.inl (by simp [playerSrc, chordS, gadgetVert, gadgetVertAt])⟩
  · exact ⟨1, Or.inl (by simp [playerSrc, chordS, gadgetVert, gadgetVertAt])⟩
  · exact ⟨3, Or.inl (by simp [playerSrc, chordS, gadgetVert, gadgetVertAt])⟩
  · exact ⟨5, Or.inl (by simp [playerSrc, chordS, gadgetVert, gadgetVertAt])⟩

lemma floor_has_subIntV {t : Nat} (a : Addr t) (q : Fin 6) (seg : Fin 9) (sub : Fin 6) :
    ∃ s : Fin 5,
      playerSrc (.floor a q seg sub) = .subIntV a q seg s ∨
      playerDst (.floor a q seg sub) = .subIntV a q seg s := by
  fin_cases sub
  · exact ⟨0, Or.inr (by simp [playerDst, subVert, subVertAt])⟩
  · exact ⟨0, Or.inl (by simp [playerSrc, subVert, subVertAt])⟩
  · exact ⟨1, Or.inl (by simp [playerSrc, subVert, subVertAt])⟩
  · exact ⟨2, Or.inl (by simp [playerSrc, subVert, subVertAt])⟩
  · exact ⟨3, Or.inl (by simp [playerSrc, subVert, subVertAt])⟩
  · exact ⟨4, Or.inl (by simp [playerSrc, subVert, subVertAt])⟩

lemma directEdge_touches_blockIntV_iff {t : Nat} (addr : Addr t) (p : PosPlayer t) :
    edgeTouches (blockIntV addr) (directEdge p) ↔ IsPlayerInBlock addr p := by
  unfold directEdge
  rw [edgeTouches_mk]
  constructor
  · exact isPlayerInBlock_of_endpoint_mem
  · intro hin
    cases p with
    | roof => cases hin
    | chord a q r =>
      obtain ⟨m, hm | hm⟩ := chord_has_mainIntV a q r
      · left; rw [hm, blockIntV, mem_filter]; exact ⟨mem_univ _, hin⟩
      · right; rw [hm, blockIntV, mem_filter]; exact ⟨mem_univ _, hin⟩
    | floor a q seg sub =>
      obtain ⟨s, hs | hs⟩ := floor_has_subIntV a q seg sub
      · left; rw [hs, blockIntV, mem_filter]; exact ⟨mem_univ _, hin⟩
      · right; rw [hs, blockIntV, mem_filter]; exact ⟨mem_univ _, hin⟩

lemma isPlayerInGadget_of_endpoint_mem {t : Nat} {addr : Addr t} {q : Fin 6} {p : PosPlayer t}
    (hmem : playerSrc p ∈ gadgetIntV addr q ∨ playerDst p ∈ gadgetIntV addr q) :
    IsPlayerInGadget addr q p := by
  have hblk : IsPlayerInBlock addr p := by
    rcases hmem with h | h
    · exact isPlayerInBlock_of_endpoint_mem (Or.inl (gadgetIntV_subset_blockIntV addr q h))
    · exact isPlayerInBlock_of_endpoint_mem (Or.inr (gadgetIntV_subset_blockIntV addr q h))
  have hgv_eq : ∀ (q' : Fin 6) (u : Fin 10),
      gadgetVert addr q' u ∈ gadgetIntV addr q → q' = q := by
    intro q' u hu
    rw [gadgetVert_eq_ite] at hu
    split_ifs at hu
    · exact absurd hu (gadgetChain_notMem_gadgetIntV addr q'.castSucc q)
    · exact absurd hu (gadgetChain_notMem_gadgetIntV addr q'.succ q)
    · rw [gadgetIntV, mem_filter] at hu
      rcases hu.2 with ⟨_, hq⟩ | ⟨_, _, hlt, _⟩; exact hq; omega
  have hsv_eq : ∀ (q' : Fin 6) (seg' : Fin 9) (s : Fin 7),
      subVert addr q' seg' s ∈ gadgetIntV addr q → q' = q := by
    intro q' seg' s hs
    rw [subVert_eq_ite] at hs
    split_ifs at hs
    · exact hgv_eq q' _ hs
    · exact hgv_eq q' _ hs
    · rw [gadgetIntV, mem_filter] at hs
      rcases hs.2 with ⟨_, hq⟩ | ⟨_, _, hlt, _⟩; exact hq; omega
  cases p with
  | roof => cases hblk
  | chord a q' r' =>
    rcases (isSubAddr_iff_eq_or_underStep addr a).mp hblk with ha_eq | ⟨⟨q₀, seg₀, sub₀⟩, hu⟩
    · have ha : a = addr := ha_eq.symm; subst a
      left
      refine ⟨rfl, ?_⟩
      rcases hmem with h | h <;> exact hgv_eq q' _ h
    · right
      have hch : addr.1.1 + 1 < t := by rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a.1.2
      have hsub_ch := (isUnderStep_iff_childAddr addr hch (q₀, seg₀, sub₀) a).mp hu
      have hboth := (player_verts_in_block_of_subAddr hsub_ch).1 q'
      rw [blockEndL_child, blockEndR_child] at hboth
      have hq₀ : q₀ = q := by
        by_contra hne
        have h_in_q₀ : ∀ u : Fin 10,
            gadgetVert a q' u ∈ gadgetIntV addr q₀ ∨
              gadgetVert a q' u = gadgetEndL addr q₀ ∨
              gadgetVert a q' u = gadgetEndR addr q₀ := by
          intro u
          rcases hboth u with hc | hL | hR
          · exact Or.inl (segIntV_subset_gadgetIntV addr q₀ seg₀
              (subCellIntV_subset_segIntV addr q₀ seg₀ sub₀ (by simp [subCellIntV, hch, hc])))
          · rw [hL, subVert_eq_ite]; split_ifs
            · rw [gadgetVert_eq_ite]; split_ifs
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · left; rw [gadgetIntV, mem_filter]; exact ⟨mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
            · exfalso; simp only [Fin.val_castSucc] at *; omega
            · left; rw [gadgetIntV, mem_filter]; exact ⟨mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
          · rw [hR, subVert_eq_ite]; split_ifs
            · exfalso; simp only [Fin.val_succ] at *; omega
            · rw [gadgetVert_eq_ite]; split_ifs
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · left; rw [gadgetIntV, mem_filter]; exact ⟨mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
            · left; rw [gadgetIntV, mem_filter]; exact ⟨mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
        have hcheck : ∀ u : Fin 10, gadgetVert a q' u ∉ gadgetIntV addr q := by
          intro u hmem_q
          rcases h_in_q₀ u with h1 | h2 | h3
          · exact Finset.disjoint_left.mp (gadgetIntV_disjoint addr hne) h1 hmem_q
          · rw [h2] at hmem_q; exact gadgetChain_notMem_gadgetIntV addr q₀.castSucc q hmem_q
          · rw [h3] at hmem_q; exact gadgetChain_notMem_gadgetIntV addr q₀.succ q hmem_q
        rcases hmem with h | h
        · exact hcheck _ h
        · exact hcheck _ h
      subst q₀
      exact ⟨seg₀, sub₀, hu⟩
  | floor a q' seg' sub' =>
    rcases (isSubAddr_iff_eq_or_underStep addr a).mp hblk with ha_eq | ⟨⟨q₀, seg₀, sub₀⟩, hu⟩
    · have ha : a = addr := ha_eq.symm; subst a
      left
      refine ⟨rfl, ?_⟩
      rcases hmem with h | h <;> exact hsv_eq q' seg' _ h
    · right
      have hch : addr.1.1 + 1 < t := by rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a.1.2
      have hsub_ch := (isUnderStep_iff_childAddr addr hch (q₀, seg₀, sub₀) a).mp hu
      have hboth := (player_verts_in_block_of_subAddr hsub_ch).2 q' seg'
      rw [blockEndL_child, blockEndR_child] at hboth
      have hq₀ : q₀ = q := by
        by_contra hne
        have hcheck : ∀ s : Fin 7, subVert a q' seg' s ∉ gadgetIntV addr q := by
          intro s hmem_q
          rcases hboth s with hc | hL | hR
          · have h1 : subVert a q' seg' s ∈ gadgetIntV addr q₀ :=
              segIntV_subset_gadgetIntV addr q₀ seg₀
                (subCellIntV_subset_segIntV addr q₀ seg₀ sub₀ (by simp [subCellIntV, hch, hc]))
            exact Finset.disjoint_left.mp (gadgetIntV_disjoint addr hne) h1 hmem_q
          · rw [hL] at hmem_q
            exact hne (hsv_eq q₀ seg₀ sub₀.castSucc hmem_q)
          · rw [hR] at hmem_q
            exact hne (hsv_eq q₀ seg₀ sub₀.succ hmem_q)
        rcases hmem with h | h
        · exact hcheck _ h
        · exact hcheck _ h
      subst q₀
      exact ⟨seg₀, sub₀, hu⟩

lemma directEdge_touches_gadgetIntV_iff {t : Nat} (addr : Addr t) (q : Fin 6) (p : PosPlayer t) :
    edgeTouches (gadgetIntV addr q) (directEdge p) ↔ IsPlayerInGadget addr q p := by
  unfold directEdge
  rw [edgeTouches_mk]
  constructor
  · exact isPlayerInGadget_of_endpoint_mem
  · intro hin
    cases p with
    | roof => cases hin
    | chord a q' r' =>
      obtain ⟨m, hm | hm⟩ := chord_has_mainIntV a q' r'
      · left; rw [hm, gadgetIntV, mem_filter]; exact ⟨mem_univ _, hin⟩
      · right; rw [hm, gadgetIntV, mem_filter]; exact ⟨mem_univ _, hin⟩
    | floor a q' seg' sub' =>
      obtain ⟨s, hs | hs⟩ := floor_has_subIntV a q' seg' sub'
      · left; rw [hs, gadgetIntV, mem_filter]; exact ⟨mem_univ _, hin⟩
      · right; rw [hs, gadgetIntV, mem_filter]; exact ⟨mem_univ _, hin⟩

lemma isPlayerInSeg_of_endpoint_mem {t : Nat} {addr : Addr t} {q : Fin 6} {seg : Fin 9}
    {p : PosPlayer t}
    (hmem : playerSrc p ∈ segIntV addr q seg ∨ playerDst p ∈ segIntV addr q seg) :
    IsPlayerInSeg addr q seg p := by
  have hgad : IsPlayerInGadget addr q p := by
    rcases hmem with h | h
    · exact isPlayerInGadget_of_endpoint_mem (Or.inl (segIntV_subset_gadgetIntV addr q seg h))
    · exact isPlayerInGadget_of_endpoint_mem (Or.inr (segIntV_subset_gadgetIntV addr q seg h))
  have hsv_eq : ∀ (seg' : Fin 9) (s : Fin 7),
      subVert addr q seg' s ∈ segIntV addr q seg → seg' = seg := by
    intro seg' s hs
    rw [subVert_eq_ite] at hs
    split_ifs at hs
    · exact absurd hs (gadgetVert_notMem_segIntV addr q q _ seg)
    · exact absurd hs (gadgetVert_notMem_segIntV addr q q _ seg)
    · rw [segIntV, mem_filter] at hs
      rcases hs.2 with ⟨_, _, hseg⟩ | ⟨_, hlt, _⟩; exact hseg; omega
  cases p with
  | roof => cases hgad
  | chord a q' r' =>
    rcases hgad with ⟨ha, hq⟩ | ⟨seg₀, sub₀, hu⟩
    · subst a; subst q'
      exfalso
      rcases hmem with h | h <;> exact gadgetVert_notMem_segIntV addr q q _ seg h
    · have hch : addr.1.1 + 1 < t := by rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a.1.2
      have hsub_ch := (isUnderStep_iff_childAddr addr hch (q, seg₀, sub₀) a).mp hu
      have hboth := (player_verts_in_block_of_subAddr hsub_ch).1 q'
      rw [blockEndL_child, blockEndR_child] at hboth
      have hseg₀ : seg₀ = seg := by
        by_contra hne
        have hcheck : ∀ u : Fin 10, gadgetVert a q' u ∉ segIntV addr q seg := by
          intro u hmem_s
          rcases hboth u with hc | hL | hR
          · have h1 : gadgetVert a q' u ∈ segIntV addr q seg₀ :=
              subCellIntV_subset_segIntV addr q seg₀ sub₀ (by simp [subCellIntV, hch, hc])
            exact Finset.disjoint_left.mp (segIntV_disjoint addr q hne) h1 hmem_s
          · rw [hL] at hmem_s; exact hne (hsv_eq seg₀ sub₀.castSucc hmem_s)
          · rw [hR] at hmem_s; exact hne (hsv_eq seg₀ sub₀.succ hmem_s)
        rcases hmem with h | h <;> exact hcheck _ h
      subst seg₀
      exact ⟨sub₀, hu⟩
  | floor a q' seg' sub' =>
    rcases hgad with ⟨ha, hq⟩ | ⟨seg₀, sub₀, hu⟩
    · subst a; subst q'
      left
      refine ⟨rfl, rfl, ?_⟩
      rcases hmem with h | h <;> exact hsv_eq seg' _ h
    · right
      have hch : addr.1.1 + 1 < t := by rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a.1.2
      have hsub_ch := (isUnderStep_iff_childAddr addr hch (q, seg₀, sub₀) a).mp hu
      have hboth := (player_verts_in_block_of_subAddr hsub_ch).2 q' seg'
      rw [blockEndL_child, blockEndR_child] at hboth
      have hseg₀ : seg₀ = seg := by
        by_contra hne
        have hcheck : ∀ s : Fin 7, subVert a q' seg' s ∉ segIntV addr q seg := by
          intro s hmem_s
          rcases hboth s with hc | hL | hR
          · have h1 : subVert a q' seg' s ∈ segIntV addr q seg₀ :=
              subCellIntV_subset_segIntV addr q seg₀ sub₀ (by simp [subCellIntV, hch, hc])
            exact Finset.disjoint_left.mp (segIntV_disjoint addr q hne) h1 hmem_s
          · rw [hL] at hmem_s; exact hne (hsv_eq seg₀ sub₀.castSucc hmem_s)
          · rw [hR] at hmem_s; exact hne (hsv_eq seg₀ sub₀.succ hmem_s)
        rcases hmem with h | h <;> exact hcheck _ h
      subst seg₀
      exact ⟨sub₀, hu⟩

lemma directEdge_touches_segIntV_iff {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 9)
    (p : PosPlayer t) :
    edgeTouches (segIntV addr q seg) (directEdge p) ↔ IsPlayerInSeg addr q seg p := by
  unfold directEdge
  rw [edgeTouches_mk]
  constructor
  · exact isPlayerInSeg_of_endpoint_mem
  · intro hin
    cases p with
    | roof => cases hin
    | chord a q' r' =>
      obtain ⟨m, hm | hm⟩ := chord_has_mainIntV a q' r'
      · left; rw [hm, segIntV, mem_filter]; exact ⟨mem_univ _, hin⟩
      · right; rw [hm, segIntV, mem_filter]; exact ⟨mem_univ _, hin⟩
    | floor a q' seg' sub' =>
      obtain ⟨s, hs | hs⟩ := floor_has_subIntV a q' seg' sub'
      · left; rw [hs, segIntV, mem_filter]; exact ⟨mem_univ _, hin⟩
      · right; rw [hs, segIntV, mem_filter]; exact ⟨mem_univ _, hin⟩

lemma directEdge_touches_subCellIntV_iff {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 9)
    (sub : Fin 6) (p : PosPlayer t) :
    edgeTouches (subCellIntV addr q seg sub) (directEdge p) ↔
      ∃ hch : addr.1.1 + 1 < t, IsPlayerInBlock (childAddr addr hch (q, seg, sub)) p := by
  unfold subCellIntV
  split_ifs with hch
  · rw [directEdge_touches_blockIntV_iff]
    exact ⟨fun h ↦ ⟨hch, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · simp [edgeTouches, hch]

lemma edgeTouches_gadgetIntV_disjoint {t : Nat} (addr : Addr t) {q₁ q₂ : Fin 6} (hne : q₁ ≠ q₂)
    {e : Sym2 (PosVertex t)} (hedge : e ∈ (posGraph t).edgeSet)
    (h1 : edgeTouches (gadgetIntV addr q₁) e) :
    ¬ edgeTouches (gadgetIntV addr q₂) e := by
  rw [posGraph, edgeSet_fromEdgeSet] at hedge
  rcases hedge.1 with ⟨p, rfl⟩
  rw [directEdge_touches_gadgetIntV_iff] at h1 ⊢
  intro h2
  cases p with
  | roof => cases h1
  | chord a q' _ | floor a q' _ _ =>
    rcases h1 with ⟨heq1, hq1⟩ | ⟨s1, b1, hu1⟩ <;>
    rcases h2 with ⟨heq2, hq2⟩ | ⟨s2, b2, hu2⟩
    · exact hne (hq1.symm.trans hq2)
    · rcases hu2 with ⟨hlt, _⟩; rw [heq1] at hlt; omega
    · rcases hu1 with ⟨hlt, _⟩; rw [heq2] at hlt; omega
    · exact hne (Prod.mk.inj (isUnderStep_unique hu1 hu2)).1

lemma edgeTouches_segIntV_disjoint {t : Nat} (addr : Addr t) (q : Fin 6) {seg₁ seg₂ : Fin 9}
    (hne : seg₁ ≠ seg₂) {e : Sym2 (PosVertex t)} (hedge : e ∈ (posGraph t).edgeSet)
    (h1 : edgeTouches (segIntV addr q seg₁) e) :
    ¬ edgeTouches (segIntV addr q seg₂) e := by
  rw [posGraph, edgeSet_fromEdgeSet] at hedge
  rcases hedge.1 with ⟨p, rfl⟩
  rw [directEdge_touches_segIntV_iff] at h1 ⊢
  intro h2
  cases p with
  | roof => cases h1
  | chord a _ _ =>
    rcases h1 with ⟨b1, hu1⟩
    rcases h2 with ⟨b2, hu2⟩
    exact hne (Prod.mk.inj (Prod.mk.inj (isUnderStep_unique hu1 hu2)).2).1
  | floor a _ _ _ =>
    rcases h1 with ⟨heq1, _, hs1⟩ | ⟨b1, hu1⟩ <;>
    rcases h2 with ⟨heq2, _, hs2⟩ | ⟨b2, hu2⟩
    · exact hne (hs1.symm.trans hs2)
    · rcases hu2 with ⟨hlt, _⟩; rw [heq1] at hlt; omega
    · rcases hu1 with ⟨hlt, _⟩; rw [heq2] at hlt; omega
    · exact hne (Prod.mk.inj (Prod.mk.inj (isUnderStep_unique hu1 hu2)).2).1

lemma edgeTouches_subCellIntV_disjoint {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 9)
    {sub₁ sub₂ : Fin 6} (hne : sub₁ ≠ sub₂) {e : Sym2 (PosVertex t)}
    (hedge : e ∈ (posGraph t).edgeSet)
    (h1 : edgeTouches (subCellIntV addr q seg sub₁) e) :
    ¬ edgeTouches (subCellIntV addr q seg sub₂) e := by
  rw [posGraph, edgeSet_fromEdgeSet] at hedge
  rcases hedge.1 with ⟨p, rfl⟩
  rw [directEdge_touches_subCellIntV_iff] at h1 ⊢
  rintro ⟨hch, h2⟩
  rcases h1 with ⟨_, h1⟩
  cases p with
  | roof => cases h1
  | chord a _ _ | floor a _ _ _ =>
    have hu1 := (isUnderStep_iff_childAddr addr hch (q, seg, sub₁) a).mpr h1
    have hu2 := (isUnderStep_iff_childAddr addr hch (q, seg, sub₂) a).mpr h2
    exact hne (Prod.mk.inj (Prod.mk.inj (isUnderStep_unique hu1 hu2)).2).2

/-! ## Section 2: Closed-Set Series Routing Across Sub-Cells and Gadgets -/

/-- Left half of subdivided floor segment `(addr, q, seg)` cut at sub-cell `sub₀ : Fin 6`. -/
def subCellLeftSet {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 9) (sub₀ : Fin 6) :
    Set (PosVertex t) :=
  {v | (∃ s : Fin 7, s.1 ≤ sub₀.1 ∧ v = subVert addr q seg s) ∨
       (∃ sub : Fin 6, sub.1 < sub₀.1 ∧ v ∈ subCellIntV addr q seg sub)}

lemma subVert_mem_subCellLeftSet_iff {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 9)
    (sub₀ : Fin 6) (s : Fin 7) :
    subVert addr q seg s ∈ subCellLeftSet addr q seg sub₀ ↔ s.1 ≤ sub₀.1 := by
  unfold subCellLeftSet
  constructor
  · rintro (⟨s', hs', heq⟩ | ⟨sub', _, hmem⟩)
    · have := congrArg Fin.val (subVert_injective addr q seg heq)
      omega
    · exfalso
      unfold subCellIntV at hmem
      split_ifs at hmem with hch
      · have h1 := vertexDepth_ge_of_mem_blockIntV hmem
        have h2 : vertexDepth (subVert addr q seg s) ≤ addr.1.1 + 1 := by
          rw [subVert_eq_ite]
          have hg1 := vertexDepth_gadgetVert_le addr q seg.castSucc
          have hg2 := vertexDepth_gadgetVert_le addr q seg.succ
          split_ifs <;> (try simp only [vertexDepth_subIntV]) <;> omega
        dsimp only [childAddr] at h1
        omega
      · simp at hmem
  · intro hle
    exact Or.inl ⟨s, hle, rfl⟩

/-- Any walk whose edges all touch `segIntV addr q seg`, avoid `directEdge (.floor addr q seg sub₀)`,
and avoid `subCellIntV addr q seg sub₀` cannot cross `subCellLeftSet addr q seg sub₀` in either
direction. -/
lemma subCellLeftSet_step_iff {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 9) (sub₀ : Fin 6)
    {x y : PosVertex t} (hadj : (posGraph t).Adj x y)
    (htouch : edgeTouches (segIntV addr q seg) s(x, y))
    (hno_dir : s(x, y) ≠ directEdge (.floor addr q seg sub₀))
    (hno_cell : ¬ edgeTouches (subCellIntV addr q seg sub₀) s(x, y)) :
    x ∈ subCellLeftSet addr q seg sub₀ ↔ y ∈ subCellLeftSet addr q seg sub₀ := by
  obtain ⟨p, hp⟩ := posGraph_adj_iff.mp hadj
  rw [hp] at htouch hno_dir hno_cell
  have hin : IsPlayerInSeg addr q seg p :=
    (directEdge_touches_segIntV_iff addr q seg p).mp htouch
  have hmem_p := Sym2.eq_iff.mp hp
  -- Show that either both endpoints of `p` lie in `subCellLeftSet`, or neither does.
  suffices hboth :
      (playerSrc p ∈ subCellLeftSet addr q seg sub₀ ∧
        playerDst p ∈ subCellLeftSet addr q seg sub₀) ∨
      (playerSrc p ∉ subCellLeftSet addr q seg sub₀ ∧
        playerDst p ∉ subCellLeftSet addr q seg sub₀) by
    rcases hmem_p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hboth with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  cases p with
  | roof => cases hin
  | chord a q' r' =>
    rcases hin with ⟨sub', hu⟩
    have hch : addr.1.1 + 1 < t := by rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a.1.2
    have hsub_ch := (isUnderStep_iff_childAddr addr hch (q, seg, sub') a).mp hu
    have hne_sub : sub' ≠ sub₀ := by
      intro rfl
      exact hno_cell ((directEdge_touches_subCellIntV_iff addr q seg sub' _).mpr ⟨hch, hsub_ch⟩)
    have hverts := (player_verts_in_block_of_subAddr hsub_ch).1 q'
    rw [blockEndL_child, blockEndR_child] at hverts
    have hin_iff : ∀ u : Fin 10,
        gadgetVert a q' u ∈ subCellLeftSet addr q seg sub₀ ↔ sub'.1 < sub₀.1 := by
      intro u
      rcases hverts u with hc | hL | hR
      · have hcell : gadgetVert a q' u ∈ subCellIntV addr q seg sub' := by
          simp [subCellIntV, hch, hc]
        constructor
        · rintro (⟨s, _, heq⟩ | ⟨sub₂, hlt₂, hc₂⟩)
          · exfalso
            have h1 := vertexDepth_ge_of_mem_blockIntV hc
            have h2 : vertexDepth (subVert addr q seg s) ≤ addr.1.1 + 1 := by
              rw [subVert_eq_ite]
              have hg1 := vertexDepth_gadgetVert_le addr q seg.castSucc
              have hg2 := vertexDepth_gadgetVert_le addr q seg.succ
              split_ifs <;> (try simp only [vertexDepth_subIntV]) <;> omega
            rw [← heq] at h2; dsimp only [childAddr] at h1; omega
          · by_cases heq₂ : sub' = sub₂
            · subst heq₂; exact hlt₂
            · exact absurd hc₂ (Finset.disjoint_left.mp
                (subCellIntV_disjoint addr q seg heq₂) hcell)
        · intro hlt
          exact Or.inr ⟨sub', hlt, hcell⟩
      · rw [hL, subVert_mem_subCellLeftSet_iff, Fin.val_castSucc]
        have : sub'.1 ≠ sub₀.1 := fun h ↦ hne_sub (Fin.ext h)
        omega
      · rw [hR, subVert_mem_subCellLeftSet_iff, Fin.val_succ]
        omega
    by_cases hlt : sub'.1 < sub₀.1
    · exact Or.inl ⟨(hin_iff _).mpr hlt, (hin_iff _).mpr hlt⟩
    · exact Or.inr ⟨mt (hin_iff _).mp hlt, mt (hin_iff _).mp hlt⟩
  | floor a q' seg' sub' =>
    rcases hin with ⟨rfl, rfl, rfl⟩ | ⟨sub₁, hu⟩
    · have hne_sub : sub' ≠ sub₀ := fun h ↦ hno_dir (by rw [h])
      dsimp only [playerSrc, playerDst]
      rw [subVert_mem_subCellLeftSet_iff, subVert_mem_subCellLeftSet_iff,
        Fin.val_castSucc, Fin.val_succ]
      have : sub'.1 ≠ sub₀.1 := fun h ↦ hne_sub (Fin.ext h)
      by_cases hlt : sub'.1 < sub₀.1
      · left; omega
      · right; omega
    · have hch : addr.1.1 + 1 < t := by rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a.1.2
      have hsub_ch := (isUnderStep_iff_childAddr addr hch (q, seg, sub₁) a).mp hu
      have hne_sub : sub₁ ≠ sub₀ := by
        intro rfl
        exact hno_cell ((directEdge_touches_subCellIntV_iff addr q seg sub₁ _).mpr ⟨hch, hsub_ch⟩)
      have hverts := (player_verts_in_block_of_subAddr hsub_ch).2 q' seg'
      rw [blockEndL_child, blockEndR_child] at hverts
      have hin_iff : ∀ s : Fin 7,
          subVert a q' seg' s ∈ subCellLeftSet addr q seg sub₀ ↔ sub₁.1 < sub₀.1 := by
        intro s
        rcases hverts s with hc | hL | hR
        · have hcell : subVert a q' seg' s ∈ subCellIntV addr q seg sub₁ := by
            simp [subCellIntV, hch, hc]
          constructor
          · rintro (⟨s₀, _, heq⟩ | ⟨sub₂, hlt₂, hc₂⟩)
            · exfalso
              have h1 := vertexDepth_ge_of_mem_blockIntV hc
              have h2 : vertexDepth (subVert addr q seg s₀) ≤ addr.1.1 + 1 := by
                rw [subVert_eq_ite]
                have hg1 := vertexDepth_gadgetVert_le addr q seg.castSucc
                have hg2 := vertexDepth_gadgetVert_le addr q seg.succ
                split_ifs <;> (try simp only [vertexDepth_subIntV]) <;> omega
              rw [← heq] at h2; dsimp only [childAddr] at h1; omega
            · by_cases heq₂ : sub₁ = sub₂
              · subst heq₂; exact hlt₂
              · exact absurd hc₂ (Finset.disjoint_left.mp
                  (subCellIntV_disjoint addr q seg heq₂) hcell)
          · intro hlt
            exact Or.inr ⟨sub₁, hlt, hcell⟩
        · rw [hL, subVert_mem_subCellLeftSet_iff, Fin.val_castSucc]
          have : sub₁.1 ≠ sub₀.1 := fun h ↦ hne_sub (Fin.ext h)
          omega
        · rw [hR, subVert_mem_subCellLeftSet_iff, Fin.val_succ]
          omega
      by_cases hlt : sub₁.1 < sub₀.1
      · exact Or.inl ⟨(hin_iff _).mpr hlt, (hin_iff _).mpr hlt⟩
      · exact Or.inr ⟨mt (hin_iff _).mp hlt, mt (hin_iff _).mp hlt⟩

/-- Left half of block `addr` cut at gadget `q₀ : Fin 6`. -/
def gadgetLeftSet {t : Nat} (addr : Addr t) (q₀ : Fin 6) : Set (PosVertex t) :=
  {v | (∃ i : Fin 7, i.1 ≤ q₀.1 ∧ v = gadgetChain addr i) ∨
       (∃ q : Fin 6, q.1 < q₀.1 ∧ v ∈ gadgetIntV addr q)}

lemma gadgetChain_mem_gadgetLeftSet_iff {t : Nat} (addr : Addr t) (q₀ : Fin 6) (i : Fin 7) :
    gadgetChain addr i ∈ gadgetLeftSet addr q₀ ↔ i.1 ≤ q₀.1 := by
  unfold gadgetLeftSet
  constructor
  · rintro (⟨i', hi', heq⟩ | ⟨q', _, hmem⟩)
    · have := congrArg Fin.val (gadgetChain_injective addr heq)
      omega
    · exact absurd hmem (gadgetChain_notMem_gadgetIntV addr i q')
  · intro hle
    exact Or.inl ⟨i, hle, rfl⟩

/-- Any step touching `blockIntV addr` that avoids `gadgetIntV addr q₀` preserves membership in
`gadgetLeftSet addr q₀`. -/
lemma gadgetLeftSet_step_iff {t : Nat} (addr : Addr t) (q₀ : Fin 6)
    {x y : PosVertex t} (hadj : (posGraph t).Adj x y)
    (htouch : edgeTouches (blockIntV addr) s(x, y))
    (hno_gad : ¬ edgeTouches (gadgetIntV addr q₀) s(x, y)) :
    x ∈ gadgetLeftSet addr q₀ ↔ y ∈ gadgetLeftSet addr q₀ := by
  obtain ⟨p, hp⟩ := posGraph_adj_iff.mp hadj
  rw [hp] at htouch hno_gad
  have hin : IsPlayerInBlock addr p :=
    (directEdge_touches_blockIntV_iff addr p).mp htouch
  have hmem_p := Sym2.eq_iff.mp hp
  -- Determine the unique gadget `q₁ ≠ q₀` of `addr` containing `p`.
  have hex_q₁ : ∃ q₁ : Fin 6, q₁ ≠ q₀ ∧ IsPlayerInGadget addr q₁ p := by
    cases p with
    | roof => cases hin
    | chord a q' r' =>
      rcases (isSubAddr_iff_eq_or_underStep addr a).mp hin with ha_eq | ⟨⟨q₁, s₁, b₁⟩, hu⟩
      · have ha : a = addr := ha_eq.symm; subst a
        refine ⟨q', ?_, Or.inl ⟨rfl, rfl⟩⟩
        intro rfl
        exact hno_gad ((directEdge_touches_gadgetIntV_iff addr q' _).mpr (Or.inl ⟨rfl, rfl⟩))
      · refine ⟨q₁, ?_, Or.inr ⟨s₁, b₁, hu⟩⟩
        intro rfl
        exact hno_gad ((directEdge_touches_gadgetIntV_iff addr q₁ _).mpr (Or.inr ⟨s₁, b₁, hu⟩))
    | floor a q' seg' sub' =>
      rcases (isSubAddr_iff_eq_or_underStep addr a).mp hin with ha_eq | ⟨⟨q₁, s₁, b₁⟩, hu⟩
      · have ha : a = addr := ha_eq.symm; subst a
        refine ⟨q', ?_, Or.inl ⟨rfl, rfl⟩⟩
        intro rfl
        exact hno_gad ((directEdge_touches_gadgetIntV_iff addr q' _).mpr (Or.inl ⟨rfl, rfl⟩))
      · refine ⟨q₁, ?_, Or.inr ⟨s₁, b₁, hu⟩⟩
        intro rfl
        exact hno_gad ((directEdge_touches_gadgetIntV_iff addr q₁ _).mpr (Or.inr ⟨s₁, b₁, hu⟩))
  obtain ⟨q₁, hne_q, hin_q₁⟩ := hex_q₁
  -- Every endpoint `z` of `p` lies in `gadgetIntV addr q₁ ∪ {gadgetEndL addr q₁, gadgetEndR addr q₁}`.
  have hends_q₁ :
      (playerSrc p ∈ gadgetIntV addr q₁ ∨
        playerSrc p = gadgetEndL addr q₁ ∨ playerSrc p = gadgetEndR addr q₁) ∧
      (playerDst p ∈ gadgetIntV addr q₁ ∨
        playerDst p = gadgetEndL addr q₁ ∨ playerDst p = gadgetEndR addr q₁) := by
    have htouch_q₁ : edgeTouches (gadgetIntV addr q₁) (directEdge p) :=
      (directEdge_touches_gadgetIntV_iff addr q₁ p).mpr hin_q₁
    have hadj_p := posGraph_adj_directEdge p
    rcases (edgeTouches_mk (gadgetIntV addr q₁) (playerSrc p) (playerDst p)).mp htouch_q₁ with hL | hR
    · exact ⟨Or.inl hL, (isTwoTerminal_gadgetIntV addr q₁).adj_subset hL hadj_p⟩
    · exact ⟨(isTwoTerminal_gadgetIntV addr q₁).adj_subset hR hadj_p.symm, Or.inl hR⟩
  have hvert_iff : ∀ z : PosVertex t,
      (z ∈ gadgetIntV addr q₁ ∨ z = gadgetEndL addr q₁ ∨ z = gadgetEndR addr q₁) →
      (z ∈ gadgetLeftSet addr q₀ ↔ q₁.1 < q₀.1) := by
    intro z hz
    rcases hz with hz_in | rfl | rfl
    · constructor
      · rintro (⟨i, _, rfl⟩ | ⟨q₂, hlt₂, hz₂⟩)
        · exact absurd hz_in (gadgetChain_notMem_gadgetIntV addr i q₁)
        · by_cases heq₂ : q₁ = q₂
          · subst heq₂; exact hlt₂
          · exact absurd hz₂ (Finset.disjoint_left.mp (gadgetIntV_disjoint addr heq₂) hz_in)
      · intro hlt
        exact Or.inr ⟨q₁, hlt, hz_in⟩
    · dsimp only [gadgetEndL]
      rw [gadgetChain_mem_gadgetLeftSet_iff, Fin.val_castSucc]
      have : q₁.1 ≠ q₀.1 := fun h ↦ hne_q (Fin.ext h)
      omega
    · dsimp only [gadgetEndR]
      rw [gadgetChain_mem_gadgetLeftSet_iff, Fin.val_succ]
      omega
  have hS := hvert_iff (playerSrc p) hends_q₁.1
  have hD := hvert_iff (playerDst p) hends_q₁.2
  rcases hmem_p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hS.trans hD.symm
  · exact hD.trans hS.symm

/-! ## Section 3: Gadget Path Projection and Properness Bridge -/

/-- Partial inverse of `gadgetVert addr q : Fin 10 → PosVertex t`. -/
def invGadgetVert {t : Nat} (addr : Addr t) (q : Fin 6) (v : PosVertex t) : Option Nat :=
  if gadgetVert addr q 0 = v then some 0
  else if gadgetVert addr q 1 = v then some 1
  else if gadgetVert addr q 2 = v then some 2
  else if gadgetVert addr q 3 = v then some 3
  else if gadgetVert addr q 4 = v then some 4
  else if gadgetVert addr q 5 = v then some 5
  else if gadgetVert addr q 6 = v then some 6
  else if gadgetVert addr q 7 = v then some 7
  else if gadgetVert addr q 8 = v then some 8
  else if gadgetVert addr q 9 = v then some 9
  else none

lemma invGadgetVert_gadgetVert {t : Nat} (addr : Addr t) (q : Fin 6) (u : Fin 10) :
    invGadgetVert addr q (gadgetVert addr q u) = some u.1 := by
  unfold invGadgetVert
  simp only [(gadgetVert_injective addr q).eq_iff]
  fin_cases u <;> decide

lemma eq_gadgetVert_of_invGadgetVert {t : Nat} {addr : Addr t} {q : Fin 6}
    {v : PosVertex t} {n : Nat} (h : invGadgetVert addr q v = some n) :
    ∃ hn : n < 10, gadgetVert addr q ⟨n, hn⟩ = v := by
  unfold invGadgetVert at h
  split_ifs at h with h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 <;> simp only [Option.some.injEq] at h
  · subst h; exact ⟨by decide, h0⟩
  · subst h; exact ⟨by decide, h1⟩
  · subst h; exact ⟨by decide, h2⟩
  · subst h; exact ⟨by decide, h3⟩
  · subst h; exact ⟨by decide, h4⟩
  · subst h; exact ⟨by decide, h5⟩
  · subst h; exact ⟨by decide, h6⟩
  · subst h; exact ⟨by decide, h7⟩
  · subst h; exact ⟨by decide, h8⟩
  · subst h; exact ⟨by decide, h9⟩

lemma invGadgetVert_inj {t : Nat} {addr : Addr t} {q : Fin 6} {x y : PosVertex t} {n : Nat}
    (hx : invGadgetVert addr q x = some n) (hy : invGadgetVert addr q y = some n) :
    x = y := by
  obtain ⟨hnx, rx⟩ := eq_gadgetVert_of_invGadgetVert hx
  obtain ⟨_, ry⟩ := eq_gadgetVert_of_invGadgetVert hy
  exact rx.symm.trans ry

lemma invGadgetVert_eq_none_of_mem_segIntV {t : Nat} {addr : Addr t} {q : Fin 6}
    {v : PosVertex t} {seg : Fin 9} (hv : v ∈ segIntV addr q seg) :
    invGadgetVert addr q v = none := by
  cases h : invGadgetVert addr q v with
  | none => rfl
  | some n =>
    obtain ⟨hn, rfl⟩ := eq_gadgetVert_of_invGadgetVert h
    exact absurd hv (gadgetVert_notMem_segIntV addr q q ⟨n, hn⟩ seg)

private lemma filterMap_invGadgetVert_seg_append {t : Nat} (addr : Addr t) (q : Fin 6)
    (seg : Fin 9) {u z b : PosVertex t}
    (q_s : (posGraph t).Walk u z) (w₂ : (posGraph t).Walk z b)
    (hq_path : q_s.IsPath)
    (hq_sup : ∀ v ∈ q_s.support, v ∈ segIntV addr q seg ∨ v = z) :
    (q_s.append w₂).support.filterMap (invGadgetVert addr q) =
      w₂.support.filterMap (invGadgetVert addr q) := by
  revert w₂
  induction q_s with
  | nil => intro _; rfl
  | @cons x y z' hadj tail_s ih =>
    intro w₂
    have hnodup := List.nodup_cons.mp hq_path.support_nodup
    have htail_path : tail_s.IsPath := Walk.IsPath.mk' hnodup.2
    have hxz : x ≠ z' := fun h_eq ↦ hnodup.1 (h_eq ▸ Walk.end_mem_support tail_s)
    have hx_seg : x ∈ segIntV addr q seg :=
      (hq_sup x List.mem_cons_self).resolve_right hxz
    have hx_none : invGadgetVert addr q x = none :=
      invGadgetVert_eq_none_of_mem_segIntV hx_seg
    have hsup : ((Walk.cons hadj tail_s).append w₂).support = x :: (tail_s.append w₂).support := rfl
    rw [hsup, List.filterMap_cons_none hx_none]
    exact ih htail_path (fun v hv ↦ hq_sup v (List.mem_cons_of_mem _ hv)) w₂

private lemma edgeOfVerts_chord_pair (r : Fin 5) :
    edgeOfVerts (chordS r).1 (chordT r).1 = some (9 + r.1) ∧
    edgeOfVerts (chordT r).1 (chordS r).1 = some (9 + r.1) := by
  fin_cases r <;> decide

private lemma edgeOfVerts_seg_pair (seg : Fin 9) :
    edgeOfVerts seg.castSucc.1 seg.succ.1 = some seg.1 ∧
    edgeOfVerts seg.succ.1 seg.castSucc.1 = some seg.1 := by
  fin_cases seg <;> decide

private lemma projectGadgetWalk_aux {t : Nat} (addr : Addr t) (q : Fin 6) :
    ∀ (n : Nat) {u v : PosVertex t} {a b : Fin 10}
      (w : (posGraph t).Walk u v),
      u = gadgetVert addr q a →
      v = gadgetVert addr q b →
      w.length ≤ n →
      w.IsPath →
      (∀ e ∈ w.edges, edgeTouches (gadgetIntV addr q) e) →
      let vp := w.support.filterMap (invGadgetVert addr q)
      IsGadgetChain vp ∧
      vp.head? = some a.1 ∧
      vp.getLast? = some b.1 ∧
      (∀ r : Fin 5, (9 + r.1) ∈ edgesOfVPath vp ↔
        directEdge (.chord addr q r) ∈ w.edges) ∧
      (∀ seg : Fin 9, seg.1 ∈ edgesOfVPath vp ↔
        ∃ e ∈ w.edges, edgeTouches (segIntV addr q seg) e) := by
  intro n
  induction n with
  | zero =>
    intro u v a b w hu hv hlen _ _
    cases w with
    | nil =>
      have hab : a = b := gadgetVert_injective addr q (hu.symm.trans hv)
      subst hab; subst hu
      simp [invGadgetVert_gadgetVert, IsGadgetChain, edgesOfVPath]
    | cons _ _ =>
      simp at hlen
  | succ n ih =>
    intro u v a b w hu hv hlen hw htouch
    cases w with
    | nil =>
      have hab : a = b := gadgetVert_injective addr q (hu.symm.trans hv)
      subst hab; subst hu
      simp [invGadgetVert_gadgetVert, IsGadgetChain, edgesOfVPath]
    | @cons _ y _ hadj rest =>
      subst hu; subst hv
      have hnodup := List.nodup_cons.mp hw.support_nodup
      have hrest_path : rest.IsPath := Walk.IsPath.mk' hnodup.2
      have hxy_touch : edgeTouches (gadgetIntV addr q) s(gadgetVert addr q a, y) :=
        htouch _ List.mem_cons_self
      obtain ⟨p, hp⟩ := posGraph_adj_iff.mp hadj
      have hin_gad : IsPlayerInGadget addr q p :=
        (directEdge_touches_gadgetIntV_iff addr q p).mp (hp ▸ hxy_touch)
      -- Split on whether `p` is one of the 5 direct chords `.chord addr q r₀`, or belongs to a floor segment `seg₀`.
      have hp_cases :
          (∃ r₀ : Fin 5, p = .chord addr q r₀) ∨
          (∃ seg₀ : Fin 9, IsPlayerInSeg addr q seg₀ p) := by
        cases p with
        | roof => cases hin_gad
        | chord a' q' r₀ =>
          rcases hin_gad with ⟨rfl, rfl⟩ | ⟨seg₀, sub₀, hu⟩
          · exact Or.inl ⟨r₀, rfl⟩
          · exact Or.inr ⟨seg₀, sub₀, hu⟩
        | floor a' q' seg₀ sub₀ =>
          rcases hin_gad with ⟨rfl, rfl⟩ | ⟨seg₁, sub₁, hu⟩
          · exact Or.inr ⟨seg₀, Or.inl ⟨rfl, rfl, rfl⟩⟩
          · exact Or.inr ⟨seg₁, Or.inr ⟨sub₁, hu⟩⟩
      rcases hp_cases with ⟨r₀, rfl⟩ | ⟨seg₀, hin_seg⟩
      · -- Case 1: direct chord step `p = .chord addr q r₀`.
        have hends := Sym2.eq_iff.mp hp
        dsimp only [playerSrc, playerDst] at hends
        have ha'_ex : ∃ a' : Fin 10, y = gadgetVert addr q a' ∧
            edgeOfVerts a.1 a'.1 = some (9 + r₀.1) := by
          rcases hends with ⟨ha_eq, hy_eq⟩ | ⟨ha_eq, hy_eq⟩
          · have ha_fin := gadgetVert_injective addr q ha_eq
            subst ha_fin
            exact ⟨chordT r₀, hy_eq, (edgeOfVerts_chord_pair r₀).1⟩
          · have ha_fin := gadgetVert_injective addr q ha_eq
            subst ha_fin
            exact ⟨chordS r₀, hy_eq, (edgeOfVerts_chord_pair r₀).2⟩
        obtain ⟨a', rfl, hev⟩ := ha'_ex
        have hrest_len : rest.length ≤ n := by
          simp only [Walk.length_cons] at hlen; omega
        have hrest_touch : ∀ e ∈ rest.edges, edgeTouches (gadgetIntV addr q) e :=
          fun e he ↦ htouch e (List.mem_cons_of_mem _ he)
        obtain ⟨hc_r, hhead_r, hlast_r, hch_r, hseg_r⟩ :=
          ih rest rfl rfl hrest_len hrest_path hrest_touch
        set vp_rest := rest.support.filterMap (invGadgetVert addr q)
        have hvp_cons :
            (Walk.cons hadj rest).support.filterMap (invGadgetVert addr q) = a.1 :: vp_rest := by
          simp [Walk.support_cons, invGadgetVert_gadgetVert, vp_rest]
        rw [hvp_cons]
        cases hvp_r : vp_rest with
        | nil => simp [hvp_r] at hhead_r
        | cons u₁ tail_r =>
          rw [hvp_r] at hc_r hhead_r hlast_r hch_r hseg_r
          simp only [List.head?_cons, Option.some.injEq] at hhead_r
          subst hhead_r
          have hed_cons :
              edgesOfVPath (a.1 :: a'.1 :: tail_r) =
                (9 + r₀.1) :: edgesOfVPath (a'.1 :: tail_r) := by
            simp [edgesOfVPath, hev]
          refine ⟨⟨a.2, by simp [hev], hc_r⟩, rfl, ?_, ?_, ?_⟩
          · simpa using hlast_r
          · intro r
            rw [hed_cons, List.mem_cons, Walk.edges_cons, List.mem_cons, hp]
            constructor
            · rintro (heq | hmem_t)
              · have hr : r = r₀ := Fin.ext (by omega)
                exact Or.inl (by rw [hr])
              · exact Or.inr ((hch_r r).mp hmem_t)
            · rintro (heq | hmem_t)
              · have hr : r = r₀ := by
                  have hinj := directEdge_injective heq
                  cases hinj; rfl
                exact Or.inl (by rw [hr])
              · exact Or.inr ((hch_r r).mpr hmem_t)
          · intro seg
            rw [hed_cons, List.mem_cons, Walk.edges_cons]
            have hne_num : seg.1 ≠ 9 + r₀.1 := by omega
            have hnot_xy : ¬ edgeTouches (segIntV addr q seg) (directEdge (.chord addr q r₀)) := by
              rw [directEdge_touches_segIntV_iff]
              rintro ⟨_, hlt, _⟩
              omega
            constructor
            · rintro (heq | hmem_t)
              · exact absurd heq hne_num
              · obtain ⟨e, he, het⟩ := (hseg_r seg).mp hmem_t
                exact ⟨e, List.mem_cons_of_mem _ he, het⟩
            · rintro ⟨e, he_cons, het⟩
              rcases List.mem_cons.mp he_cons with rfl | he_rest
              · rw [hp] at het; exact absurd het hnot_xy
              · exact Or.inr ((hseg_r seg).mpr ⟨e, he_rest, het⟩)
      · -- Case 2: floor segment traversal through `segIntV addr q seg₀`.
        have hxy_seg : edgeTouches (segIntV addr q seg₀) s(gadgetVert addr q a, y) := by
          rw [hp, directEdge_touches_segIntV_iff]
          exact hin_seg
        have ha_not_seg : gadgetVert addr q a ∉ segIntV addr q seg₀ :=
          gadgetVert_notMem_segIntV addr q q a seg₀
        have hb_not_seg : gadgetVert addr q b ∉ segIntV addr q seg₀ :=
          gadgetVert_notMem_segIntV addr q q b seg₀
        have hy_seg : y ∈ segIntV addr q seg₀ :=
          ((edgeTouches_mk _ _ _).mp hxy_seg).resolve_left ha_not_seg
        have ha_bd : a = seg₀.castSucc ∨ a = seg₀.succ := by
          rcases (isTwoTerminal_segIntV addr q seg₀).adj_subset hy_seg hadj.symm with ha_in | hL | hR
          · exact absurd ha_in ha_not_seg
          · exact Or.inl (gadgetVert_injective addr q hL)
          · exact Or.inr (gadgetVert_injective addr q hR)
        obtain ⟨z, hz_bd, q_seg, w₂, hrest_eq, hq_ed, hq_sup⟩ :=
          prefix_exit_of_mem (isTwoTerminal_segIntV addr q seg₀) rest hy_seg hb_not_seg
        have hz_ne_x : z ≠ gadgetVert addr q a := by
          intro h_eq
          subst z
          have hx_in_rest : gadgetVert addr q a ∈ rest.support := by
            rw [hrest_eq, Walk.support_append]
            exact List.mem_append_left _ (Walk.end_mem_support q_seg)
          exact hnodup.1 hx_in_rest
        have ha'_ex : ∃ a' : Fin 10, z = gadgetVert addr q a' ∧
            edgeOfVerts a.1 a'.1 = some seg₀.1 := by
          rcases hz_bd with rfl | rfl <;> rcases ha_bd with rfl | rfl
          · exact absurd rfl hz_ne_x
          · exact ⟨seg₀.castSucc, rfl, (edgeOfVerts_seg_pair seg₀).2⟩
          · exact ⟨seg₀.succ, rfl, (edgeOfVerts_seg_pair seg₀).1⟩
          · exact absurd rfl hz_ne_x
        obtain ⟨a', hza', hev⟩ := ha'_ex
        subst hza'
        have hq_path : q_seg.IsPath := isPath_of_append_left (hrest_eq ▸ hrest_path)
        have hw₂_path : w₂.IsPath := isPath_of_append_right (hrest_eq ▸ hrest_path)
        have hw₂_len : w₂.length ≤ n := by
          have hlen_app : rest.length = q_seg.length + w₂.length := by
            rw [hrest_eq, Walk.length_append]
          simp only [Walk.length_cons] at hlen
          omega
        have hw₂_touch : ∀ e ∈ w₂.edges, edgeTouches (gadgetIntV addr q) e := by
          intro e he
          apply htouch e
          rw [Walk.edges_cons, hrest_eq, Walk.edges_append]
          exact List.mem_cons_of_mem _ (List.mem_append_right _ he)
        obtain ⟨hc_2, hhead_2, hlast_2, hch_2, hseg_2⟩ :=
          ih w₂ rfl rfl hw₂_len hw₂_path hw₂_touch
        set vp_2 := w₂.support.filterMap (invGadgetVert addr q)
        have hvp_eq :
            (Walk.cons hadj rest).support.filterMap (invGadgetVert addr q) = a.1 :: vp_2 := by
          rw [Walk.support_cons, List.filterMap_cons_some (invGadgetVert_gadgetVert addr q a),
            hrest_eq, filterMap_invGadgetVert_seg_append addr q seg₀ q_seg w₂ hq_path hq_sup]
        rw [hvp_eq]
        cases hvp2 : vp_2 with
        | nil => simp [hvp2] at hhead_2
        | cons u₁ tail_2 =>
          rw [hvp2] at hc_2 hhead_2 hlast_2 hch_2 hseg_2
          simp only [List.head?_cons, Option.some.injEq] at hhead_2
          subst hhead_2
          have hed_cons :
              edgesOfVPath (a.1 :: a'.1 :: tail_2) =
                seg₀.1 :: edgesOfVPath (a'.1 :: tail_2) := by
            simp [edgesOfVPath, hev]
          refine ⟨⟨a.2, by simp [hev], hc_2⟩, rfl, ?_, ?_, ?_⟩
          · simpa using hlast_2
          · intro r
            rw [hed_cons, List.mem_cons, Walk.edges_cons, hrest_eq, Walk.edges_append]
            have hne_num : 9 + r.1 ≠ seg₀.1 := by omega
            have hnot_ch_seg :
                ¬ edgeTouches (segIntV addr q seg₀) (directEdge (.chord addr q r)) := by
              rw [directEdge_touches_segIntV_iff]
              rintro ⟨_, hlt, _⟩
              omega
            constructor
            · rintro (heq | hmem_2)
              · exact absurd heq hne_num
              · exact List.mem_cons_of_mem _ (List.mem_append_right _ ((hch_2 r).mp hmem_2))
            · intro hmem_all
              rcases List.mem_cons.mp hmem_all with heq_xy | hmem_app
              · exfalso; rw [← heq_xy] at hxy_seg; exact hnot_ch_seg hxy_seg
              · rcases List.mem_append.mp hmem_app with hmem_q | hmem_2
                · exact absurd (hq_ed _ hmem_q) hnot_ch_seg
                · exact Or.inr ((hch_2 r).mpr hmem_2)
          · intro seg
            rw [hed_cons, List.mem_cons, Walk.edges_cons, hrest_eq, Walk.edges_append]
            constructor
            · rintro (heq | hmem_2)
              · have hseg_eq : seg = seg₀ := Fin.ext heq
                subst hseg_eq
                exact ⟨s(gadgetVert addr q a, y), List.mem_cons_self, hxy_seg⟩
              · obtain ⟨e, he, het⟩ := (hseg_2 seg).mp hmem_2
                exact ⟨e, List.mem_cons_of_mem _ (List.mem_append_right _ he), het⟩
            · rintro ⟨e, he_all, het⟩
              by_cases hseg_eq : seg = seg₀
              · subst hseg_eq; exact Or.inl rfl
              · right
                rcases List.mem_cons.mp he_all with rfl | he_app
                · exfalso
                  exact edgeTouches_segIntV_disjoint addr q (Ne.symm hseg_eq)
                    ((posGraph t).mem_edgeSet.mpr hadj) hxy_seg het
                · rcases List.mem_append.mp he_app with he_q | he_2
                  · exfalso
                    exact edgeTouches_segIntV_disjoint addr q (Ne.symm hseg_eq)
                      (Walk.edges_subset_edgeSet q_seg he_q) (hq_ed e he_q) het
                  · exact (hseg_2 seg).mpr ⟨e, he_2, het⟩

/-- Projection of a gadget-confined simple path `P : (posGraph t).Path (gadgetVert addr q a) (gadgetVert addr q b)`
onto its duplicate-free macro-vertex sequence `vp ∈ genVPaths a.1 b.1`. -/
def projectGadgetPath {t : Nat} (addr : Addr t) (q : Fin 6) {u v : PosVertex t}
    (P : (posGraph t).Path u v) : List Nat :=
  P.1.support.filterMap (invGadgetVert addr q)

theorem projectGadgetPath_spec {t : Nat} (addr : Addr t) (q : Fin 6) {a b : Fin 10}
    (P : (posGraph t).Path (gadgetVert addr q a) (gadgetVert addr q b))
    (htouch : ∀ e ∈ P.1.edges, edgeTouches (gadgetIntV addr q) e) :
    let vp := projectGadgetPath addr q P
    vp ∈ genVPaths a.1 b.1 ∧
    vp.Nodup ∧
    (∀ r : Fin 5, (9 + r.1) ∈ edgesOfVPath vp ↔
      directEdge (.chord addr q r) ∈ P.1.edges) ∧
    (∀ seg : Fin 9, seg.1 ∈ edgesOfVPath vp ↔
      ∃ e ∈ P.1.edges, edgeTouches (segIntV addr q seg) e) := by
  have hnodup : (projectGadgetPath addr q P).Nodup :=
    P.2.support_nodup.filterMap (fun _ _ _ hx hy ↦ invGadgetVert_inj hx hy)
  obtain ⟨hc, hhead, hlast, hch, hseg⟩ :=
    projectGadgetWalk_aux addr q P.1.length P.1 rfl rfl (le_refl _) P.2 htouch
  exact ⟨mem_genVPaths hc hnodup hhead hlast, hnodup, hch, hseg⟩

/-- Any two simple paths `P₁, P₂` supported on edges of equilibrium strategies `σ i₁` and `σ i₂`
project to `vpathProper`-compatible macro-vertex paths. -/
theorem vpathProper_projectGadgetPath {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    {σ : (posGame t ε h0 h1).Profile} (hNash : (posGame t ε h0 h1).IsPureNash σ)
    (addr : Addr t) (q : Fin 6) {i₁ i₂ : PosPlayer t}
    {u₁ v₁ u₂ v₂ : PosVertex t}
    (P₁ : (posGraph t).Path u₁ v₁) (P₂ : (posGraph t).Path u₂ v₂)
    (hP₁ : ∀ e ∈ P₁.1.edges, e ∈ (σ i₁).1.edges)
    (hP₂ : ∀ e ∈ P₂.1.edges, e ∈ (σ i₂).1.edges) :
    vpathProper (projectGadgetPath addr q P₁) (projectGadgetPath addr q P₂) = true := by
  let G := posGame t ε h0 h1
  apply vpathProper_of_betweenList_eq
  intro u hu1 w hw2 hu2 hw1
  obtain ⟨x₁, hx₁_sup, hx₁_inv⟩ := List.mem_filterMap.mp hu1
  obtain ⟨x₂, hx₂_sup, hx₂_inv⟩ := List.mem_filterMap.mp hu2
  have hx_eq : x₁ = x₂ := invGadgetVert_inj hx₁_inv hx₂_inv
  subst hx_eq
  obtain ⟨y₁, hy₁_sup, hy₁_inv⟩ := List.mem_filterMap.mp hw1
  obtain ⟨y₂, hy₂_sup, hy₂_inv⟩ := List.mem_filterMap.mp hw2
  have hy_eq : y₁ = y₂ := invGadgetVert_inj hy₁_inv hy₂_inv
  subst hy_eq
  obtain ⟨Q₁, hQ₁_ed, hQ₁_sup⟩ := subpath_of_betweenList P₁ hx₁_sup hy₁_sup
  obtain ⟨Q₂, hQ₂_ed, hQ₂_sup⟩ := subpath_of_betweenList P₂ hx₂_sup hy₂_sup
  have hQ_eq : Q₁ = Q₂ := by
    apply G.nash_subpath_eq (posGame_cost_pos h0 h1) hNash Q₁ Q₂
    · intro e he
      apply mem_union_left
      exact (G.mem_pathEdgeFinset _ _).mpr (hP₁ e (hQ₁_ed e ((G.mem_pathEdgeFinset _ _).mp he)))
    · intro e he
      apply mem_union_right
      exact (G.mem_pathEdgeFinset _ _).mpr (hP₂ e (hQ₂_ed e ((G.mem_pathEdgeFinset _ _).mp he)))
  have hsup_eq : betweenList x₁ y₁ P₁.1.support = betweenList x₁ y₁ P₂.1.support := by
    rw [← hQ₁_sup, ← hQ₂_sup, hQ_eq]
  have hmap := congrArg (List.filterMap (invGadgetVert addr q)) hsup_eq
  rw [betweenList_filterMap (invGadgetVert addr q) hx₁_inv hy₁_inv
        (fun z hz ↦ invGadgetVert_inj hz hx₁_inv)
        (fun z hz ↦ invGadgetVert_inj hz hy₁_inv),
      betweenList_filterMap (invGadgetVert addr q) hx₁_inv hy₁_inv
        (fun z hz ↦ invGadgetVert_inj hz hx₁_inv)
        (fun z hz ↦ invGadgetVert_inj hz hy₁_inv)] at hmap
  exact hmap

/-! ## Section 4: Block Invariant and Floor Sub-Edge Non-Increasingness -/

/-- External players crossing `blockIntV addr` under profile `σ`. -/
noncomputable def extPlayers {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (σ : (posGame t ε h0 h1).Profile) (addr : Addr t) : Finset (PosPlayer t) :=
  univ.filter fun p ↦
    ¬ IsPlayerInBlock addr p ∧
    ∃ e ∈ (σ p).1.edges, edgeTouches (blockIntV addr) e

/-- External players crossing `gadgetIntV addr q` under profile `σ`. -/
noncomputable def gadgetExtPlayers {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (σ : (posGame t ε h0 h1).Profile) (addr : Addr t) (q : Fin 6) : Finset (PosPlayer t) :=
  univ.filter fun p ↦
    ¬ IsPlayerInGadget addr q p ∧
    ∃ e ∈ (σ p).1.edges, edgeTouches (gadgetIntV addr q) e

/-- Bottom-up inductive invariant (Bilò–Caragiannis–Fanelli–Monaco Lemma 1) at block `addr`. -/
structure BlockInvariant {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (σ : (posGame t ε h0 h1).Profile) (addr : Addr t) : Prop where
  confined :
    ∀ p : PosPlayer t, IsPlayerInBlock addr p →
      ∀ e ∈ (σ p).1.edges, edgeTouches (blockIntV addr) e
  floor_choice :
    ∀ (q : Fin 6) (seg : Fin 9) (sub : Fin 6),
      let F := PosPlayer.floor addr q seg sub
      directEdge F ∈ (posGame t ε h0 h1).pathEdgeFinset (σ F) ∨
        ∃ hch : addr.1.1 + 1 < t,
          ∀ e ∈ (σ F).1.edges,
            edgeTouches (blockIntV (childAddr addr hch (q, seg, sub))) e
  vacuum_chords :
    extPlayers h0 h1 σ addr = ∅ →
      ∀ (q : Fin 6) (r : Fin 5),
        directEdge (.chord addr q r) ∈
          (posGame t ε h0 h1).pathEdgeFinset (σ (.chord addr q r))
  ext_cost_gt :
    ∀ p ∈ extPlayers h0 h1 σ addr,
      blockScale ε addr / ((extPlayers h0 h1 σ addr).card : ℝ) <
        ∑ e ∈ ((posGame t ε h0 h1).pathEdgeFinset (σ p)).filter
            (edgeTouches (blockIntV addr)),
          (posGame t ε h0 h1).cost e / ((posGame t ε h0 h1).edgeLoad σ e : ℝ)

lemma walk_crosses_subCell {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 9) (sub : Fin 6)
    {u v : PosVertex t} (w : (posGraph t).Walk u v)
    (htouch : ∀ e ∈ w.edges, edgeTouches (segIntV addr q seg) e)
    (hu : u ∈ subCellLeftSet addr q seg sub)
    (hv : v ∉ subCellLeftSet addr q seg sub) :
    directEdge (.floor addr q seg sub) ∈ w.edges ∨
      ∃ e ∈ w.edges, edgeTouches (subCellIntV addr q seg sub) e := by
  by_contra hnot
  rcases not_or.mp hnot with ⟨hno_d, hno_c⟩
  have hv_mem : v ∈ subCellLeftSet addr q seg sub := by
    apply walk_closed_mem w _ hu
    intro x y hxy hx
    have hadj : (posGraph t).Adj x y :=
      (posGraph t).mem_edgeSet.mp (Walk.edges_subset_edgeSet w hxy)
    exact (subCellLeftSet_step_iff addr q seg sub hadj (htouch _ hxy)
      (fun hd ↦ hno_d (hd ▸ hxy)) (fun hc ↦ hno_c ⟨s(x, y), hxy, hc⟩)).mp hx
  exact hv hv_mem

lemma walk_crosses_gadget {t : Nat} (addr : Addr t) (q : Fin 6)
    {u v : PosVertex t} (w : (posGraph t).Walk u v)
    (htouch : ∀ e ∈ w.edges, edgeTouches (blockIntV addr) e)
    (hu : u ∈ gadgetLeftSet addr q)
    (hv : v ∉ gadgetLeftSet addr q) :
    ∃ e ∈ w.edges, edgeTouches (gadgetIntV addr q) e := by
  by_contra hnot
  have hv_mem : v ∈ gadgetLeftSet addr q := by
    apply walk_closed_mem w _ hu
    intro x y hxy hx
    have hadj : (posGraph t).Adj x y :=
      (posGraph t).mem_edgeSet.mp (Walk.edges_subset_edgeSet w hxy)
    exact (gadgetLeftSet_step_iff addr q hadj (htouch _ hxy)
      (fun hg ↦ hnot ⟨s(x, y), hxy, hg⟩)).mp hx
  exact hv hv_mem

/-- Helper: any two simple paths with different edge-touching predicates on a non-empty terminal
pair cannot both be sub-paths of equilibrium strategies. -/
lemma nash_disjoint_subpaths_false {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    {σ : (posGame t ε h0 h1).Profile} (hNash : (posGame t ε h0 h1).IsPureNash σ)
    {i j : PosPlayer t} {L R : PosVertex t} (hne : L ≠ R) (I : Finset (PosVertex t))
    (Q_out Q_in : (posGraph t).Path L R)
    (hout_sub : ∀ e ∈ Q_out.1.edges, e ∈ (σ i).1.edges)
    (hin_sub : ∀ e ∈ Q_in.1.edges, e ∈ (σ j).1.edges)
    (hout_no : ∀ e ∈ Q_out.1.edges, ¬ edgeTouches I e)
    (hin_yes : ∀ e ∈ Q_in.1.edges, edgeTouches I e) :
    False := by
  let G := posGame t ε h0 h1
  have hQ_eq : Q_out = Q_in := by
    apply G.nash_subpath_eq (posGame_cost_pos h0 h1) hNash Q_out Q_in
    · intro e he
      exact mem_union_left _ ((G.mem_pathEdgeFinset _ _).mpr
        (hout_sub e ((G.mem_pathEdgeFinset _ _).mp he)))
    · intro e he
      exact mem_union_right _ ((G.mem_pathEdgeFinset _ _).mpr
        (hin_sub e ((G.mem_pathEdgeFinset _ _).mp he)))
  rcases Q_out with ⟨wq, hpath⟩
  cases wq with
  | nil => exact hne rfl
  | @cons _ v _ _ _ =>
    have hno := hout_no s(L, v) List.mem_cons_self
    have hyes : edgeTouches I s(L, v) := by
      have hm : s(L, v) ∈ Q_in.1.edges := by rw [← hQ_eq]; exact List.mem_cons_self
      exact hin_yes s(L, v) hm
    exact hno hyes

/-- Floor sub-edge non-increasingness at `addr` assuming child `BlockInvariant` holds for all child
blocks under `addr`. -/
theorem floor_choice_step {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    {σ : (posGame t ε h0 h1).Profile} (hNash : (posGame t ε h0 h1).IsPureNash σ)
    (addr : Addr t)
    (hchild : ∀ (q' : Fin 6) (seg' : Fin 9) (sub' : Fin 6) (hch : addr.1.1 + 1 < t),
      BlockInvariant h0 h1 σ (childAddr addr hch (q', seg', sub')))
    (q : Fin 6) (seg : Fin 9) (sub₀ : Fin 6) :
    let F₀ := PosPlayer.floor addr q seg sub₀
    directEdge F₀ ∈ (posGame t ε h0 h1).pathEdgeFinset (σ F₀) ∨
      ∃ hch : addr.1.1 + 1 < t,
        ∀ e ∈ (σ F₀).1.edges,
          edgeTouches (blockIntV (childAddr addr hch (q, seg, sub₀))) e := by
  let G := posGame t ε h0 h1
  set F₀ := PosPlayer.floor addr q seg sub₀
  by_cases hdir₀ : directEdge F₀ ∈ G.pathEdgeFinset (σ F₀)
  · exact Or.inl hdir₀
  by_cases htouch_c₀ : ∃ e ∈ (σ F₀).1.edges, edgeTouches (subCellIntV addr q seg sub₀) e
  · right
    rcases htouch_c₀ with ⟨e₀, he₀, het₀⟩
    unfold subCellIntV at het₀
    split_ifs at het₀ with hch
    · refine ⟨hch, ?_⟩
      set child₀ := childAddr addr hch (q, seg, sub₀)
      have hTT₀ : IsTwoTerminal (posGraph t) (blockIntV child₀) (G.src F₀) (G.dst F₀) := by
        simpa only [G, posGame, F₀, child₀, playerSrc, playerDst,
          blockEndL_child, blockEndR_child] using isTwoTerminal_blockIntV child₀
      obtain ⟨Q₀, hQ₀_ed, _⟩ :=
        hTT₀.extract_crossing (σ F₀) hTT₀.left_notMem hTT₀.right_notMem ⟨e₀, he₀, het₀⟩
      have hF₀_eq : σ F₀ = Q₀ := by
        apply G.nash_subpath_eq (posGame_cost_pos h0 h1) (i := F₀) (j := F₀) hNash (σ F₀) Q₀
        · intro e he; exact mem_union_left _ he
        · intro e he
          exact mem_union_left _ ((G.mem_pathEdgeFinset _ _).mpr
            ((hQ₀_ed e ((G.mem_pathEdgeFinset _ _).mp he)).1))
      intro e he
      rw [hF₀_eq] at he
      exact (hQ₀_ed e he).2
    · simp [edgeTouches] at het₀
  -- Neither `directEdge F₀` nor `subCellIntV addr q seg sub₀` is used by `σ F₀`; derive a contradiction!
  exfalso
  have hno_dir₀ : directEdge F₀ ∉ (σ F₀).1.edges := by
    simpa only [G.mem_pathEdgeFinset] using hdir₀
  have hTT_seg := isTwoTerminal_segIntV addr q seg
  -- `σ F₀` must use at least one edge not touching `segIntV addr q seg`.
  have hex_out : ∃ e ∈ (σ F₀).1.edges, ¬ edgeTouches (segIntV addr q seg) e := by
    by_contra hall_not
    have hall_in : ∀ e ∈ (σ F₀).1.edges, edgeTouches (segIntV addr q seg) e :=
      fun e he ↦ Classical.not_not.mp fun hn ↦ hall_not ⟨e, he, hn⟩
    have hsrc_L : G.src F₀ ∈ subCellLeftSet addr q seg sub₀ := by
      dsimp only [G, posGame, F₀, playerSrc]
      rw [subVert_mem_subCellLeftSet_iff, Fin.val_castSucc]
    have hdst_notL : G.dst F₀ ∉ subCellLeftSet addr q seg sub₀ := by
      dsimp only [G, posGame, F₀, playerDst]
      rw [subVert_mem_subCellLeftSet_iff, Fin.val_succ]
      omega
    rcases walk_crosses_subCell addr q seg sub₀ (σ F₀).1 hall_in hsrc_L hdst_notL with hd | hc
    · exact hno_dir₀ hd
    · exact htouch_c₀ hc
  -- Extract escape path `Q_esc` of `σ F₀` between `subVert 0` and `subVert 6`.
  have hF_in_seg : ∀ sub : Fin 6,
      (G.src (.floor addr q seg sub) ∈ segIntV addr q seg ∨
        G.src (.floor addr q seg sub) = gadgetVert addr q seg.castSucc ∨
        G.src (.floor addr q seg sub) = gadgetVert addr q seg.succ) ∧
      (G.dst (.floor addr q seg sub) ∈ segIntV addr q seg ∨
        G.dst (.floor addr q seg sub) = gadgetVert addr q seg.castSucc ∨
        G.dst (.floor addr q seg sub) = gadgetVert addr q seg.succ) ∧
      (G.src (.floor addr q seg sub) ∈ segIntV addr q seg ∨
        G.dst (.floor addr q seg sub) ∈ segIntV addr q seg) := by
    intro sub
    have h1 : ∀ s : Fin 7,
        subVert addr q seg s ∈ segIntV addr q seg ∨
          subVert addr q seg s = gadgetVert addr q seg.castSucc ∨
          subVert addr q seg s = gadgetVert addr q seg.succ := by
      intro s
      rw [subVert_eq_ite]
      split_ifs
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · left; rw [segIntV, mem_filter]; exact ⟨mem_univ _, Or.inl ⟨rfl, rfl, rfl⟩⟩
    refine ⟨h1 sub.castSucc, h1 sub.succ, ?_⟩
    obtain ⟨s, hs | hs⟩ := floor_has_subIntV addr q seg sub
    · left; dsimp only [G, posGame]; rw [hs, segIntV, mem_filter]
      exact ⟨mem_univ _, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · right; dsimp only [G, posGame]; rw [hs, segIntV, mem_filter]
      exact ⟨mem_univ _, Or.inl ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨Q_esc, hQesc⟩ :=
    hTT_seg.extract_escape (σ F₀) (hF_in_seg sub₀).1 (hF_in_seg sub₀).2.1
      (hF_in_seg sub₀).2.2 hex_out
  -- No player outside `IsPlayerInSeg addr q seg` can touch `segIntV addr q seg`.
  have hno_ext_seg : ∀ p : PosPlayer t,
      (∃ e ∈ (σ p).1.edges, edgeTouches (segIntV addr q seg) e) →
        IsPlayerInSeg addr q seg p := by
    intro p hex_p
    by_contra hnot_p
    have hs_not : G.src p ∉ segIntV addr q seg := fun h ↦
      hnot_p (isPlayerInSeg_of_endpoint_mem (Or.inl h))
    have hd_not : G.dst p ∉ segIntV addr q seg := fun h ↦
      hnot_p (isPlayerInSeg_of_endpoint_mem (Or.inr h))
    obtain ⟨Q_in, hQin_ed, _⟩ := hTT_seg.extract_crossing (σ p) hs_not hd_not hex_p
    exact nash_disjoint_subpaths_false h0 h1 hNash hTT_seg.ne (segIntV addr q seg) Q_esc Q_in
      (fun e he ↦ (hQesc e he).1) (fun e he ↦ (hQin_ed e he).1)
      (fun e he ↦ (hQesc e he).2) (fun e he ↦ (hQin_ed e he).2)
  -- `σ F₀` must cross every other sub-cell `sub₁ ≠ sub₀`.
  have hcross_other : ∀ sub₁ : Fin 6, sub₁ ≠ sub₀ →
      directEdge (.floor addr q seg sub₁) ∈ (σ F₀).1.edges ∨
        ∃ e ∈ (σ F₀).1.edges, edgeTouches (subCellIntV addr q seg sub₁) e := by
    intro sub₁ hne₁
    obtain ⟨e_out, he_out, hnot_out⟩ := hex_out
    have hv_ex : ∃ v_out ∈ (σ F₀).1.support, v_out ∉ segIntV addr q seg := by
      induction e_out using Sym2.ind with
      | _ u₀ v₀ =>
        refine ⟨u₀, Walk.fst_mem_support_of_mem_edges (σ F₀).1 he_out, ?_⟩
        intro hu₀
        exact hnot_out ((edgeTouches_mk _ u₀ v₀).mpr (Or.inl hu₀))
    obtain ⟨v_out, hv_sup, hv_not⟩ := hv_ex
    let w₀ : (posGraph t).Walk (playerSrc F₀) (playerDst F₀) := (σ F₀).1
    let w_pre : (posGraph t).Walk (playerSrc F₀) v_out := w₀.takeUntil v_out hv_sup
    let w_suf : (posGraph t).Walk v_out (playerDst F₀) := w₀.dropUntil v_out hv_sup
    have hw_spec : w_pre.append w_suf = w₀ := Walk.take_spec w₀ hv_sup
    have hpre_sub : ∀ e ∈ w_pre.edges, e ∈ (σ F₀).1.edges := by
      intro e he
      have : e ∈ w₀.edges := by rw [← hw_spec, Walk.edges_append]; exact List.mem_append_left _ he
      exact this
    have hsuf_sub : ∀ e ∈ w_suf.edges, e ∈ (σ F₀).1.edges := by
      intro e he
      have : e ∈ w₀.edges := by rw [← hw_spec, Walk.edges_append]; exact List.mem_append_right _ he
      exact this
    have hne_val : sub₁.1 ≠ sub₀.1 := fun h ↦ hne₁ (Fin.ext h)
    by_cases hlt : sub₁.1 < sub₀.1
    · have hsrc_in : G.src F₀ ∈ segIntV addr q seg := by
        dsimp only [G, posGame, F₀, playerSrc]
        rw [subVert_eq_ite]
        have h1 : sub₀.castSucc.1 ≠ 0 := by simp only [Fin.val_castSucc]; omega
        have h2 : sub₀.castSucc.1 ≠ 6 := by simp only [Fin.val_castSucc]; omega
        simp only [h1, h2, ↓reduceDIte, segIntV, mem_filter, mem_univ, true_and]
        exact Or.inl ⟨rfl, rfl, rfl⟩
      obtain ⟨b_L, hb_L, q_L, _, hpre_eq, hqL_ed, _⟩ :=
        prefix_exit_of_mem hTT_seg w_pre hsrc_in hv_not
      have hqL_in_F₀ : ∀ e ∈ q_L.edges, e ∈ (σ F₀).1.edges := by
        intro e he; apply hpre_sub; rw [hpre_eq, Walk.edges_append]; exact List.mem_append_left _ he
      have hb_eq : b_L = subVert addr q seg 0 := by
        rcases hb_L with rfl | rfl
        · rfl
        · exfalso
          have hL0 : G.src F₀ ∈ subCellLeftSet addr q seg sub₀ := by
            dsimp only [G, posGame, F₀, playerSrc]
            rw [subVert_mem_subCellLeftSet_iff, Fin.val_castSucc]
          have hR0 : gadgetVert addr q seg.succ ∉ subCellLeftSet addr q seg sub₀ := by
            rw [← subVert_six, subVert_mem_subCellLeftSet_iff]; omega
          rcases walk_crosses_subCell addr q seg sub₀ q_L hqL_ed hL0 hR0 with hd | ⟨e, he, hc⟩
          · exact hno_dir₀ (hqL_in_F₀ _ hd)
          · exact htouch_c₀ ⟨e, hqL_in_F₀ _ he, hc⟩
      subst hb_eq
      have h0_L1 : subVert addr q seg 0 ∈ subCellLeftSet addr q seg sub₁ := by
        rw [subVert_mem_subCellLeftSet_iff]; omega
      have hsrc_notL1 : G.src F₀ ∉ subCellLeftSet addr q seg sub₁ := by
        dsimp only [G, posGame, F₀, playerSrc]
        rw [subVert_mem_subCellLeftSet_iff, Fin.val_castSucc]; omega
      have hrev_ed : ∀ e ∈ q_L.reverse.edges, edgeTouches (segIntV addr q seg) e := by
        intro e he; rw [Walk.edges_reverse, List.mem_reverse] at he; exact hqL_ed e he
      rcases walk_crosses_subCell addr q seg sub₁ q_L.reverse hrev_ed h0_L1 hsrc_notL1 with
        hd | ⟨e, he, hc⟩
      · rw [Walk.edges_reverse, List.mem_reverse] at hd
        exact Or.inl (hqL_in_F₀ _ hd)
      · rw [Walk.edges_reverse, List.mem_reverse] at he
        exact Or.inr ⟨e, hqL_in_F₀ _ he, hc⟩
    · have hgt : sub₀.1 < sub₁.1 := by omega
      have hdst_in : G.dst F₀ ∈ segIntV addr q seg := by
        dsimp only [G, posGame, F₀, playerDst]
        rw [subVert_eq_ite]
        have h1 : sub₀.succ.1 ≠ 0 := by simp only [Fin.val_succ]; omega
        have h2 : sub₀.succ.1 ≠ 6 := by simp only [Fin.val_succ]; omega
        simp only [h1, h2, ↓reduceDIte, segIntV, mem_filter, mem_univ, true_and]
        exact Or.inl ⟨rfl, rfl, rfl⟩
      obtain ⟨b_R, hb_R, q_R, _, hsuf_eq, hqR_ed, _⟩ :=
        prefix_exit_of_mem hTT_seg w_suf.reverse hdst_in hv_not
      have hqR_in_F₀ : ∀ e ∈ q_R.edges, e ∈ (σ F₀).1.edges := by
        intro e he
        have he_rev : e ∈ w_suf.reverse.edges := by
          rw [hsuf_eq, Walk.edges_append]; exact List.mem_append_left _ he
        rw [Walk.edges_reverse, List.mem_reverse] at he_rev
        exact hsuf_sub e he_rev
      have hb_eq : b_R = subVert addr q seg 6 := by
        rcases hb_R with rfl | rfl
        · exfalso
          have hL0 : gadgetVert addr q seg.castSucc ∈ subCellLeftSet addr q seg sub₀ := by
            rw [← subVert_zero, subVert_mem_subCellLeftSet_iff]; omega
          have hR0 : G.dst F₀ ∉ subCellLeftSet addr q seg sub₀ := by
            dsimp only [G, posGame, F₀, playerDst]
            rw [subVert_mem_subCellLeftSet_iff, Fin.val_succ]; omega
          have hrev_ed : ∀ e ∈ q_R.reverse.edges, edgeTouches (segIntV addr q seg) e := by
            intro e he; rw [Walk.edges_reverse, List.mem_reverse] at he; exact hqR_ed e he
          rcases walk_crosses_subCell addr q seg sub₀ q_R.reverse hrev_ed hL0 hR0 with
            hd | ⟨e, he, hc⟩
          · rw [Walk.edges_reverse, List.mem_reverse] at hd
            exact hno_dir₀ (hqR_in_F₀ _ hd)
          · rw [Walk.edges_reverse, List.mem_reverse] at he
            exact htouch_c₀ ⟨e, hqR_in_F₀ _ he, hc⟩
        · rfl
      subst hb_eq
      have hdst_L1 : G.dst F₀ ∈ subCellLeftSet addr q seg sub₁ := by
        dsimp only [G, posGame, F₀, playerDst]
        rw [subVert_mem_subCellLeftSet_iff, Fin.val_succ]; omega
      have h6_notL1 : subVert addr q seg 6 ∉ subCellLeftSet addr q seg sub₁ := by
        rw [subVert_mem_subCellLeftSet_iff]; omega
      rcases walk_crosses_subCell addr q seg sub₁ q_R hqR_ed hdst_L1 h6_notL1 with
        hd | ⟨e, he, hc⟩
      · exact Or.inl (hqR_in_F₀ _ hd)
      · exact Or.inr ⟨e, hqR_in_F₀ _ he, hc⟩
  -- By `nash_subpath_eq`, every other floor sub-edge player `F₁` (`sub₁ ≠ sub₀`) is confined to its own cell!
  let inCellEdge (sub₁ : Fin 6) (e : Sym2 (PosVertex t)) : Prop :=
    e = directEdge (.floor addr q seg sub₁) ∨ edgeTouches (subCellIntV addr q seg sub₁) e
  have hdec_cell : ∀ sub₁ e, Decidable (inCellEdge sub₁ e) := fun _ _ ↦ by
    unfold inCellEdge; infer_instance
  let _ := hdec_cell
  have hother_confined : ∀ sub₁ : Fin 6, sub₁ ≠ sub₀ →
      ∀ e ∈ (σ (.floor addr q seg sub₁)).1.edges, inCellEdge sub₁ e := by
    intro sub₁ hne₁
    set F₁ := PosPlayer.floor addr q seg sub₁
    rcases hcross_other sub₁ hne₁ with hd₁ | ⟨e₁, he₁, hc₁⟩
    · have hadj₁ : G.graph.Adj (G.src F₁) (G.dst F₁) := posGraph_adj_directEdge F₁
      let P₁ : G.graph.Path (G.src F₁) (G.dst F₁) := G.singleEdgePath hadj₁
      have hF₁_eq : σ F₁ = P₁ := by
        apply G.nash_subpath_eq (posGame_cost_pos h0 h1) (i := F₁) (j := F₀) hNash (σ F₁) P₁
        · intro e he; exact mem_union_left _ he
        · intro e he
          dsimp only [P₁] at he
          rw [G.pathEdgeFinset_singleEdgePath, mem_singleton] at he
          subst he
          exact mem_union_right _ ((G.mem_pathEdgeFinset _ _).mpr hd₁)
      intro e he
      rw [hF₁_eq] at he
      have hm : e ∈ G.pathEdgeFinset P₁ := (G.mem_pathEdgeFinset _ _).mpr he
      dsimp only [P₁] at hm
      rw [G.pathEdgeFinset_singleEdgePath, mem_singleton] at hm
      exact Or.inl hm
    · unfold subCellIntV at hc₁
      split_ifs at hc₁ with hch
      · set child₁ := childAddr addr hch (q, seg, sub₁)
        have hTT₁ : IsTwoTerminal (posGraph t) (blockIntV child₁) (G.src F₁) (G.dst F₁) := by
          simpa only [G, posGame, F₁, child₁, playerSrc, playerDst,
            blockEndL_child, blockEndR_child] using isTwoTerminal_blockIntV child₁
        have hF₀_src_not : G.src F₀ ∉ blockIntV child₁ := by
          intro hm
          have h1 := vertexDepth_ge_of_mem_blockIntV hm
          have h2 : vertexDepth (G.src F₀) ≤ addr.1.1 + 1 := by
            dsimp only [G, posGame, F₀, playerSrc]; rw [subVert_eq_ite]
            have g1 := vertexDepth_gadgetVert_le addr q seg.castSucc
            have g2 := vertexDepth_gadgetVert_le addr q seg.succ
            split_ifs <;> (try simp only [vertexDepth_subIntV]) <;> omega
          dsimp only [child₁, childAddr] at h1; omega
        have hF₀_dst_not : G.dst F₀ ∉ blockIntV child₁ := by
          intro hm
          have h1 := vertexDepth_ge_of_mem_blockIntV hm
          have h2 : vertexDepth (G.dst F₀) ≤ addr.1.1 + 1 := by
            dsimp only [G, posGame, F₀, playerDst]; rw [subVert_eq_ite]
            have g1 := vertexDepth_gadgetVert_le addr q seg.castSucc
            have g2 := vertexDepth_gadgetVert_le addr q seg.succ
            split_ifs <;> (try simp only [vertexDepth_subIntV]) <;> omega
          dsimp only [child₁, childAddr] at h1; omega
        obtain ⟨P₁, hP₁_ed, _⟩ :=
          hTT₁.extract_crossing (σ F₀) hF₀_src_not hF₀_dst_not ⟨e₁, he₁, hc₁⟩
        have hF₁_eq : σ F₁ = P₁ := by
          apply G.nash_subpath_eq (posGame_cost_pos h0 h1) (i := F₁) (j := F₀) hNash (σ F₁) P₁
          · intro e he; exact mem_union_left _ he
          · intro e he
            exact mem_union_right _ ((G.mem_pathEdgeFinset _ _).mpr
              ((hP₁_ed e ((G.mem_pathEdgeFinset _ _).mp he)).1))
        intro e he
        rw [hF₁_eq] at he
        right
        simp only [subCellIntV, hch, ↓reduceDIte]
        exact (hP₁_ed e he).2
      · simp [edgeTouches] at hc₁
  -- Disjointness of `inCellEdge sub₁` and `inCellEdge sub₂` for `sub₁ ≠ sub₂` on `G.graph.edgeSet`.
  have hcell_disj : ∀ {sub₁ sub₂ : Fin 6}, sub₁ ≠ sub₂ →
      ∀ {e : Sym2 (PosVertex t)}, e ∈ (posGraph t).edgeSet →
        inCellEdge sub₁ e → ¬ inCellEdge sub₂ e := by
    intro sub₁ sub₂ hne e hedge h1 h2
    rcases h1 with rfl | ht1 <;> rcases h2 with heq2 | ht2
    · exact hne (by cases directEdge_injective heq2; rfl)
    · rw [directEdge_touches_subCellIntV_iff] at ht2
      rcases ht2 with ⟨hch, hsub⟩
      rcases hsub with ⟨hle, _⟩; dsimp only [childAddr] at hle; omega
    · rw [heq2, directEdge_touches_subCellIntV_iff] at ht1
      rcases ht1 with ⟨hch, hsub⟩
      rcases hsub with ⟨hle, _⟩; dsimp only [childAddr] at hle; omega
    · exact edgeTouches_subCellIntV_disjoint addr q seg hne hedge ht1 ht2
  -- Payment lower bound `c₀ / 2` on each of the 5 other sub-cells `sub₁ ≠ sub₀`.
  set c₀ : ℝ := playerEdgeCost ε F₀
  have hc₀_pos : 0 < c₀ := playerEdgeCost_pos h0 h1 F₀
  have hcell_cost : ∀ sub₁ ∈ (univ : Finset (Fin 6)).erase sub₀,
      c₀ / 2 ≤
        ∑ e ∈ (G.pathEdgeFinset (σ F₀)).filter (inCellEdge sub₁),
          G.cost e / (G.edgeLoad σ e : ℝ) := by
    intro sub₁ hmem₁
    have hne₁ : sub₁ ≠ sub₀ := ne_of_mem_erase hmem₁
    set F₁ := PosPlayer.floor addr q seg sub₁
    rcases hcross_other sub₁ hne₁ with hd₁ | ⟨e₁, he₁, hc₁⟩
    · -- `F₀` uses `directEdge F₁`; only `F₀` and `F₁` can use `directEdge F₁`!
      have hload_le : G.edgeLoad σ (directEdge F₁) ≤ 2 := by
        unfold ShapleyNetworkGame.edgeLoad
        have hsub_pair :
            univ.filter (fun p : PosPlayer t ↦ directEdge F₁ ∈ G.pathEdgeFinset (σ p)) ⊆
              ({F₀, F₁} : Finset (PosPlayer t)) := by
          intro p hp
          rw [mem_filter] at hp
          have hp_ed : directEdge F₁ ∈ (σ p).1.edges := (G.mem_pathEdgeFinset _ _).mp hp.2
          have hf1_seg : edgeTouches (segIntV addr q seg) (directEdge F₁) :=
            (directEdge_touches_segIntV_iff addr q seg F₁).mpr (Or.inl ⟨rfl, rfl, rfl⟩)
          have hp_in_seg : IsPlayerInSeg addr q seg p :=
            hno_ext_seg p ⟨directEdge F₁, hp_ed, hf1_seg⟩
          cases p with
          | roof => cases hp_in_seg
          | chord a' q_c r_c =>
            rcases hp_in_seg with ⟨sub', hu⟩
            have hch : addr.1.1 + 1 < t := by
              rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a'.1.2
            have hsub_ch := (isUnderStep_iff_childAddr addr hch (q, seg, sub') a').mp hu
            have hconf := (hchild q seg sub' hch).confined (.chord a' q_c r_c) hsub_ch _ hp_ed
            rw [directEdge_touches_blockIntV_iff] at hconf
            rcases hconf with ⟨hle, _⟩; dsimp only [childAddr] at hle; omega
          | floor a' q' seg' sub' =>
            rcases hp_in_seg with ⟨rfl, rfl, rfl⟩ | ⟨sub'', hu⟩
            · by_cases h0' : sub' = sub₀
              · subst h0'; simp [F₀]
              · by_cases h1' : sub' = sub₁
                · subst h1'; simp [F₁]
                · exfalso
                  exact hcell_disj h1' ((posGraph t).mem_edgeSet.mpr (posGraph_adj_directEdge F₁))
                    (hother_confined sub' h0' _ hp_ed) (Or.inl rfl)
            · exfalso
              have hch : addr.1.1 + 1 < t := by
                rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a'.1.2
              have hsub_ch := (isUnderStep_iff_childAddr addr hch (q, seg, sub'') a').mp hu
              have hconf := (hchild q seg sub'' hch).confined (.floor a' q' seg' sub') hsub_ch _ hp_ed
              rw [directEdge_touches_blockIntV_iff] at hconf
              rcases hconf with ⟨hle, _⟩; dsimp only [childAddr] at hle; omega
        exact (card_le_card hsub_pair).trans card_le_two
      have hd₁_mem : directEdge F₁ ∈ (G.pathEdgeFinset (σ F₀)).filter (inCellEdge sub₁) :=
        mem_filter.mpr ⟨(G.mem_pathEdgeFinset _ _).mpr hd₁, Or.inl rfl⟩
      have hload_pos : 0 < G.edgeLoad σ (directEdge F₁) :=
        G.edgeLoad_pos_of_mem ((G.mem_pathEdgeFinset _ _).mpr hd₁)
      have hcost_eq : G.cost (directEdge F₁) = c₀ := by
        rw [posGame_cost_directEdge h0 h1 F₁]
        rfl
      calc c₀ / 2
          ≤ G.cost (directEdge F₁) / (G.edgeLoad σ (directEdge F₁) : ℝ) := by
            rw [hcost_eq]
            exact div_le_div_of_nonneg_left hc₀_pos.le
              (Nat.cast_pos.mpr hload_pos) (by exact_mod_cast hload_le)
        _ ≤ ∑ e ∈ (G.pathEdgeFinset (σ F₀)).filter (inCellEdge sub₁),
              G.cost e / (G.edgeLoad σ e : ℝ) :=
            single_le_sum (fun e _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _)) hd₁_mem
    · -- `F₀` crosses child under-block `child₁`; `extPlayers σ child₁ ⊆ {F₀, F₁}`!
      unfold subCellIntV at hc₁
      split_ifs at hc₁ with hch
      · set child₁ := childAddr addr hch (q, seg, sub₁)
        have hF₀_ext : F₀ ∈ extPlayers h0 h1 σ child₁ := by
          rw [extPlayers, mem_filter]
          refine ⟨mem_univ _, ?_, e₁, he₁, hc₁⟩
          rintro ⟨hle, _⟩; dsimp only [child₁, childAddr] at hle; omega
        have hext_le : (extPlayers h0 h1 σ child₁).card ≤ 2 := by
          have hsub_pair : extPlayers h0 h1 σ child₁ ⊆ ({F₀, F₁} : Finset (PosPlayer t)) := by
            intro p hp
            rw [extPlayers, mem_filter] at hp
            obtain ⟨_, hnot_in_c₁, ep, hep_ed, hep_touch⟩ := hp
            have hep_cell : edgeTouches (subCellIntV addr q seg sub₁) ep := by
              simpa only [subCellIntV, hch, ↓reduceDIte] using hep_touch
            have hep_seg : edgeTouches (segIntV addr q seg) ep := by
              rcases hep_touch with ⟨v, hv_c, hv_ep⟩
              exact ⟨v, subCellIntV_subset_segIntV addr q seg sub₁
                (by simpa only [subCellIntV, hch, ↓reduceDIte] using hv_c), hv_ep⟩
            have hp_in_seg : IsPlayerInSeg addr q seg p :=
              hno_ext_seg p ⟨ep, hep_ed, hep_seg⟩
            cases p with
            | roof => cases hp_in_seg
            | chord a' q_c r_c =>
              rcases hp_in_seg with ⟨sub', hu⟩
              have hsub_ch := (isUnderStep_iff_childAddr addr hch (q, seg, sub') a').mp hu
              by_cases hs_eq : sub' = sub₁
              · subst hs_eq; exact absurd hsub_ch hnot_in_c₁
              · exfalso
                have hconf := (hchild q seg sub' hch).confined (.chord a' q_c r_c) hsub_ch _ hep_ed
                have hconf_cell : edgeTouches (subCellIntV addr q seg sub') ep := by
                  simpa only [subCellIntV, hch, ↓reduceDIte] using hconf
                exact edgeTouches_subCellIntV_disjoint addr q seg hs_eq
                  (Walk.edges_subset_edgeSet (σ _).1 hep_ed) hconf_cell hep_cell
            | floor a' q' seg' sub' =>
              rcases hp_in_seg with ⟨rfl, rfl, rfl⟩ | ⟨sub'', hu⟩
              · by_cases h0' : sub' = sub₀
                · subst h0'; simp [F₀]
                · by_cases h1' : sub' = sub₁
                  · subst h1'; simp [F₁]
                  · exfalso
                    exact hcell_disj h1' (Walk.edges_subset_edgeSet (σ _).1 hep_ed)
                      (hother_confined sub' h0' _ hep_ed) (Or.inr hep_cell)
              · exfalso
                have hsub_ch := (isUnderStep_iff_childAddr addr hch (q, seg, sub'') a').mp hu
                by_cases hs_eq : sub'' = sub₁
                · subst hs_eq; exact hnot_in_c₁ hsub_ch
                · have hconf := (hchild q seg sub'' hch).confined (.floor a' q' seg' sub') hsub_ch _ hep_ed
                  have hconf_cell : edgeTouches (subCellIntV addr q seg sub'') ep := by
                    simpa only [subCellIntV, hch, ↓reduceDIte] using hconf
                  exact edgeTouches_subCellIntV_disjoint addr q seg hs_eq
                    (Walk.edges_subset_edgeSet (σ _).1 hep_ed) hconf_cell hep_cell
          exact (card_le_card hsub_pair).trans card_le_two
        have hext_pos : 0 < (extPlayers h0 h1 σ child₁).card :=
          card_pos.mpr ⟨F₀, hF₀_ext⟩
        have hgt := (hchild q seg sub₁ hch).ext_cost_gt F₀ hF₀_ext
        have hscale_eq : blockScale ε child₁ = c₀ := by
          rw [blockScale_child]
          rfl
        have hfilt_sub :
            (G.pathEdgeFinset (σ F₀)).filter (edgeTouches (blockIntV child₁)) ⊆
              (G.pathEdgeFinset (σ F₀)).filter (inCellEdge sub₁) := by
          intro e he
          rw [mem_filter] at he ⊢
          refine ⟨he.1, Or.inr ?_⟩
          simpa only [subCellIntV, hch, ↓reduceDIte] using he.2
        calc c₀ / 2
            ≤ blockScale ε child₁ / ((extPlayers h0 h1 σ child₁).card : ℝ) := by
              rw [hscale_eq]
              exact div_le_div_of_nonneg_left hc₀_pos.le
                (Nat.cast_pos.mpr hext_pos) (by exact_mod_cast hext_le)
          _ ≤ ∑ e ∈ (G.pathEdgeFinset (σ F₀)).filter (edgeTouches (blockIntV child₁)),
                G.cost e / (G.edgeLoad σ e : ℝ) := hgt.le
          _ ≤ ∑ e ∈ (G.pathEdgeFinset (σ F₀)).filter (inCellEdge sub₁),
                G.cost e / (G.edgeLoad σ e : ℝ) :=
              sum_le_sum_of_subset_of_nonneg hfilt_sub
                (fun e _ _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _))
      · simp [edgeTouches] at hc₁
  -- Combine the 5 disjoint sub-cells `sub₁ ∈ univ.erase sub₀`: `playerCost σ F₀ ≥ (5/2) c₀ > c₀`!
  have hpaiwise_disj :
      Set.PairwiseDisjoint ((univ : Finset (Fin 6)).erase sub₀ : Set (Fin 6))
        (fun sub₁ ↦ (G.pathEdgeFinset (σ F₀)).filter (inCellEdge sub₁)) := by
    intro sub₁ _ sub₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [mem_filter] at he1 he2
    have hedge : e ∈ (posGraph t).edgeSet :=
      Walk.edges_subset_edgeSet (σ F₀).1 ((G.mem_pathEdgeFinset _ _).mp he1.1)
    exact hcell_disj hne hedge he1.2 he2.2
  have hbi_sub :
      ((univ : Finset (Fin 6)).erase sub₀).biUnion
        (fun sub₁ ↦ (G.pathEdgeFinset (σ F₀)).filter (inCellEdge sub₁)) ⊆
        G.pathEdgeFinset (σ F₀) := by
    intro e he
    rw [mem_biUnion] at he
    rcases he with ⟨_, _, hf⟩
    exact (mem_filter.mp hf).1
  have hcard5 : ((univ : Finset (Fin 6)).erase sub₀).card = 5 := by
    rw [card_erase_of_mem (mem_univ sub₀), card_univ, Fintype.card_fin]
  have hcost_ge : (5 : ℝ) * (c₀ / 2) ≤ G.playerCost σ F₀ := by
    calc (5 : ℝ) * (c₀ / 2)
        = ∑ _ ∈ (univ : Finset (Fin 6)).erase sub₀, (c₀ / 2) := by
          rw [sum_const, hcard5, nsmul_eq_mul, Nat.cast_ofNat]
      _ ≤ ∑ sub₁ ∈ (univ : Finset (Fin 6)).erase sub₀,
            ∑ e ∈ (G.pathEdgeFinset (σ F₀)).filter (inCellEdge sub₁),
              G.cost e / (G.edgeLoad σ e : ℝ) :=
          sum_le_sum hcell_cost
      _ = ∑ e ∈ ((univ : Finset (Fin 6)).erase sub₀).biUnion
            (fun sub₁ ↦ (G.pathEdgeFinset (σ F₀)).filter (inCellEdge sub₁)),
            G.cost e / (G.edgeLoad σ e : ℝ) :=
          (sum_biUnion hpaiwise_disj).symm
      _ ≤ G.playerCost σ F₀ :=
          sum_le_sum_of_subset_of_nonneg hbi_sub
            (fun e _ _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _))
  have hadj_F₀ : G.graph.Adj (G.src F₀) (G.dst F₀) := posGraph_adj_directEdge F₀
  have hdev_le :
      G.playerCost (Function.update σ F₀ (G.singleEdgePath hadj_F₀)) F₀ ≤ c₀ := by
    have hle := G.playerCost_update_singleEdge_le_cost σ F₀ hadj_F₀
    have heq : G.cost s(G.src F₀, G.dst F₀) = c₀ := posGame_cost_directEdge h0 h1 F₀
    linarith
  have hnash_le := hNash F₀ (G.singleEdgePath hadj_F₀)
  linarith

lemma floor_confined_of_choice {t : Nat} {ε : ℝ} {h0 : 0 < ε} {h1 : ε ≤ 1}
    {σ : (posGame t ε h0 h1).Profile} {addr : Addr t} {q : Fin 6} {seg : Fin 9} {sub : Fin 6}
    (hfc :
      let F := PosPlayer.floor addr q seg sub
      directEdge F ∈ (posGame t ε h0 h1).pathEdgeFinset (σ F) ∨
        ∃ hch : addr.1.1 + 1 < t,
          ∀ e ∈ (σ F).1.edges,
            edgeTouches (blockIntV (childAddr addr hch (q, seg, sub))) e) :
    ∀ e ∈ (σ (.floor addr q seg sub)).1.edges, edgeTouches (segIntV addr q seg) e := by
  let G := posGame t ε h0 h1
  set F := PosPlayer.floor addr q seg sub
  rcases hfc with hdir | ⟨hch, hch_ed⟩
  · have hsing := isPath_edges_eq_singleton_of_mem (σ F)
      ((G.mem_pathEdgeFinset (σ F) (directEdge F)).mp hdir)
    intro e he
    rw [hsing, List.mem_singleton] at he
    subst he
    exact (directEdge_touches_segIntV_iff addr q seg F).mpr (Or.inl ⟨rfl, rfl, rfl⟩)
  · intro e he
    rcases hch_ed e he with ⟨v, hv_c, hv_e⟩
    exact ⟨v, subCellIntV_subset_segIntV addr q seg sub (by simp [subCellIntV, hch, hv_c]), hv_e⟩


/-! # Part 6: the single-gadget bridge -/


open Finset SimpleGraph

private lemma list_filter_five_eq_card {L0 L1 L2 L3 L4 : List Nat} (e : Nat) :
    (([L0, L1, L2, L3, L4].filter fun p ↦ p.contains e).length) =
      ((univ : Finset (Fin 5)).filter fun r : Fin 5 ↦
        ([L0, L1, L2, L3, L4].getD r.1 []).contains e).card := by
  have huniv : (univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
  rw [huniv]
  by_cases h0 : e ∈ L0 <;> by_cases h1 : e ∈ L1 <;>
    by_cases h2 : e ∈ L2 <;> by_cases h3 : e ∈ L3 <;> by_cases h4 : e ∈ L4 <;>
    simp [List.filter, List.getD, h0, h1, h2, h3, h4, Finset.filter_insert, Finset.filter_singleton]

/-- Exact common crossing path across `gadgetIntV addr q` shared by all players in
`gadgetExtPlayers h0 h1 σ addr q` when nonempty. -/
lemma gadgetExtPlayers_common_crossing {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    {σ : (posGame t ε h0 h1).Profile} (hNash : (posGame t ε h0 h1).IsPureNash σ)
    (addr : Addr t) (q : Fin 6) {p₀ : PosPlayer t}
    (hp₀ : p₀ ∈ gadgetExtPlayers h0 h1 σ addr q) :
    ∃ Q_ext : (posGraph t).Path (gadgetVert addr q 0) (gadgetVert addr q 9),
      ∀ p ∈ gadgetExtPlayers h0 h1 σ addr q,
        (∀ e ∈ Q_ext.1.edges, e ∈ (σ p).1.edges ∧ edgeTouches (gadgetIntV addr q) e) ∧
        (∀ e ∈ (σ p).1.edges, edgeTouches (gadgetIntV addr q) e → e ∈ Q_ext.1.edges) := by
  let G := posGame t ε h0 h1
  have hTT_gad :
      IsTwoTerminal (posGraph t) (gadgetIntV addr q)
        (gadgetVert addr q 0) (gadgetVert addr q 9) :=
    isTwoTerminal_gadgetIntV addr q
  have hex_one :
      ∀ p ∈ gadgetExtPlayers h0 h1 σ addr q,
        ∃ Q : (posGraph t).Path (gadgetVert addr q 0) (gadgetVert addr q 9),
          (∀ e ∈ Q.1.edges, e ∈ (σ p).1.edges ∧ edgeTouches (gadgetIntV addr q) e) ∧
          (∀ e ∈ (σ p).1.edges, edgeTouches (gadgetIntV addr q) e → e ∈ Q.1.edges) := by
    intro p hp
    rw [gadgetExtPlayers, mem_filter] at hp
    obtain ⟨_, hnot_in, hex_e⟩ := hp
    have hs_not : G.src p ∉ gadgetIntV addr q := fun hm ↦
      hnot_in (isPlayerInGadget_of_endpoint_mem (Or.inl hm))
    have hd_not : G.dst p ∉ gadgetIntV addr q := fun hm ↦
      hnot_in (isPlayerInGadget_of_endpoint_mem (Or.inr hm))
    obtain ⟨Q, hQ_ed, hQ_all, _⟩ := hTT_gad.extract_crossing_exact (σ p) hs_not hd_not hex_e
    exact ⟨Q, hQ_ed, hQ_all⟩
  obtain ⟨Q₀, hQ₀_ed, _⟩ := hex_one p₀ hp₀
  refine ⟨Q₀, fun p hp ↦ ?_⟩
  obtain ⟨Qp, hQp_ed, hQp_all⟩ := hex_one p hp
  have hQp_eq : Qp = Q₀ := by
    apply G.nash_subpath_eq (posGame_cost_pos h0 h1) (i := p) (j := p₀) hNash Qp Q₀
    · intro e he
      exact mem_union_left _ ((G.mem_pathEdgeFinset _ _).mpr
        ((hQp_ed e ((G.mem_pathEdgeFinset _ _).mp he)).1))
    · intro e he
      exact mem_union_right _ ((G.mem_pathEdgeFinset _ _).mpr
        ((hQ₀_ed e ((G.mem_pathEdgeFinset _ _).mp he)).1))
  subst hQp_eq
  exact ⟨hQp_ed, hQp_all⟩

/-- **Single-Gadget Equilibrium Analysis**:
Assuming all child blocks under `addr` satisfy `BlockInvariant`, all floor sub-edge players at `addr`
satisfy `floor_choice`, and all 5 internal chord players of `(addr, q)` stay inside `gadgetIntV addr q`:
1. If `gadgetExtPlayers h0 h1 σ addr q = ∅`, all 4 chord players of `(addr, q)` use their direct
   chord edges.
2. Every `p ∈ gadgetExtPlayers h0 h1 σ addr q` pays strictly more than
   `(blockScale ε addr / 6) / (gadgetExtPlayers h0 h1 σ addr q).card` on edges touching
   `gadgetIntV addr q`. -/
theorem singleGadget_analysis {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    {σ : (posGame t ε h0 h1).Profile} (hNash : (posGame t ε h0 h1).IsPureNash σ)
    (addr : Addr t)
    (hchild : ∀ (q' : Fin 6) (seg' : Fin 9) (sub' : Fin 6) (hch : addr.1.1 + 1 < t),
      BlockInvariant h0 h1 σ (childAddr addr hch (q', seg', sub')))
    (hfloor : ∀ (q' : Fin 6) (seg' : Fin 9) (sub' : Fin 6),
      let F := PosPlayer.floor addr q' seg' sub'
      directEdge F ∈ (posGame t ε h0 h1).pathEdgeFinset (σ F) ∨
        ∃ hch : addr.1.1 + 1 < t,
          ∀ e ∈ (σ F).1.edges,
            edgeTouches (blockIntV (childAddr addr hch (q', seg', sub'))) e)
    (q : Fin 6)
    (hchord_q : ∀ r : Fin 5, ∀ e ∈ (σ (.chord addr q r)).1.edges,
      edgeTouches (gadgetIntV addr q) e) :
    (gadgetExtPlayers h0 h1 σ addr q = ∅ →
      ∀ r : Fin 5,
        directEdge (.chord addr q r) ∈
          (posGame t ε h0 h1).pathEdgeFinset (σ (.chord addr q r))) ∧
    (∀ p ∈ gadgetExtPlayers h0 h1 σ addr q,
      (blockScale ε addr / 6) / ((gadgetExtPlayers h0 h1 σ addr q).card : ℝ) <
        ∑ e ∈ ((posGame t ε h0 h1).pathEdgeFinset (σ p)).filter
            (edgeTouches (gadgetIntV addr q)),
          (posGame t ε h0 h1).cost e / ((posGame t ε h0 h1).edgeLoad σ e : ℝ)) := by
  let G := posGame t ε h0 h1
  set ExtQ := gadgetExtPlayers h0 h1 σ addr q
  set h : Nat := ExtQ.card
  have hb_pos : 0 < blockScale ε addr := blockScale_pos h0 h1 addr
  have ha_pos : 0 < alphaParam ε := alphaParam_pos h0 h1
  set scaleQ : ℝ := blockScale ε addr / (6 * alphaParam ε)
  have hscaleQ_pos : 0 < scaleQ := by positivity
  -- Project the 5 internal chord players' paths to `genVPaths`.
  let Pch (r : Fin 5) : (posGraph t).Path
      (gadgetVert addr q (chordS r)) (gadgetVert addr q (chordT r)) :=
    σ (.chord addr q r)
  let vp (r : Fin 5) : List Nat := projectGadgetPath addr q (Pch r)
  have hvp_spec : ∀ r : Fin 5,
      vp r ∈ genVPaths (chordS r).1 (chordT r).1 ∧
      (vp r).Nodup ∧
      (∀ r' : Fin 5, (9 + r'.1) ∈ edgesOfVPath (vp r) ↔
        directEdge (.chord addr q r') ∈ (σ (.chord addr q r)).1.edges) ∧
      (∀ seg : Fin 9, seg.1 ∈ edgesOfVPath (vp r) ↔
        ∃ e ∈ (σ (.chord addr q r)).1.edges, edgeTouches (segIntV addr q seg) e) :=
    fun r ↦ projectGadgetPath_spec addr q (Pch r) (hchord_q r)
  have hvp_prop : ∀ r₁ r₂ : Fin 5, vpathProper (vp r₁) (vp r₂) = true :=
    fun r₁ r₂ ↦ vpathProper_projectGadgetPath h0 h1 hNash addr q
      (Pch r₁) (Pch r₂) (fun _ he ↦ he) (fun _ he ↦ he)
  set eprof : List (List Nat) :=
    [vp 0, vp 1, vp 2, vp 3, vp 4].map edgesOfVPath
  have heprof_get : ∀ r : Fin 5, eprof.getD r.1 [] = edgesOfVPath (vp r) := by
    intro r; fin_cases r <;> rfl
  -- Shared cost-translation core parameterized by `(ex : List Nat)` satisfying external load characterization.
  have hcore :
      ∀ (ex : List Nat),
        (∀ r : Fin 5,
          (ExtQ.filter fun p ↦ directEdge (.chord addr q r) ∈ G.pathEdgeFinset (σ p)).card =
            if ex.contains (9 + r.1) then h else 0) →
        (∀ seg : Fin 9,
          (ExtQ.filter fun p ↦
            ∃ e ∈ (σ p).1.edges, edgeTouches (segIntV addr q seg) e).card ≤
            if ex.contains seg.1 then h else 0) →
        (∀ r : Fin 5,
          G.edgeLoad σ (directEdge (.chord addr q r)) = edgeLoadIn eprof ex h (9 + r.1)) ∧
        (∀ (player : PosPlayer t) {u_s u_t : Fin 10}
            (P : (posGraph t).Path (gadgetVert addr q u_s) (gadgetVert addr q u_t)),
          (¬ ∃ seg sub,
            ∃ hch : addr.1.1 + 1 < t,
              IsPlayerInBlock (childAddr addr hch (q, seg, sub)) player) →
          (∀ e ∈ P.1.edges, e ∈ (σ player).1.edges ∧ edgeTouches (gadgetIntV addr q) e) →
          scaleQ * ∑ m ∈ (edgesOfVPath (projectGadgetPath addr q P)).toFinset,
              xParam ε m / (edgeLoadIn eprof ex h m : ℝ) ≤
            ∑ e' ∈ (G.pathEdgeFinset (σ player)).filter (edgeTouches (gadgetIntV addr q)),
              G.cost e' / (G.edgeLoad σ e' : ℝ)) := by
    intro ex hext_ch hext_seg
    have hch_load : ∀ r : Fin 5,
        G.edgeLoad σ (directEdge (.chord addr q r)) = edgeLoadIn eprof ex h (9 + r.1) := by
      intro r
      unfold ShapleyNetworkGame.edgeLoad
      set S := univ.filter (fun p : PosPlayer t ↦
        directEdge (.chord addr q r) ∈ G.pathEdgeFinset (σ p))
      have hsplit :
          (S.filter (IsPlayerInGadget addr q)).card +
            (S.filter fun p ↦ ¬ IsPlayerInGadget addr q p).card = S.card := by
        have hdisj : Disjoint (S.filter (IsPlayerInGadget addr q))
            (S.filter fun p ↦ ¬ IsPlayerInGadget addr q p) :=
          disjoint_filter.mpr (fun _ _ h1 h2 ↦ h2 h1)
        have hun : S.filter (IsPlayerInGadget addr q) ∪
            S.filter (fun p ↦ ¬ IsPlayerInGadget addr q p) = S := by
          ext p; simp only [mem_union, mem_filter]; tauto
        rw [← card_union_of_disjoint hdisj, hun]
      have hSout :
          S.filter (fun p ↦ ¬ IsPlayerInGadget addr q p) =
            ExtQ.filter (fun p ↦ directEdge (.chord addr q r) ∈ G.pathEdgeFinset (σ p)) := by
        ext p
        simp only [S, ExtQ, gadgetExtPlayers, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hp_mem, hnot_in⟩
          refine ⟨⟨hnot_in, directEdge (.chord addr q r), (G.mem_pathEdgeFinset _ _).mp hp_mem, ?_⟩,
            hp_mem⟩
          exact (directEdge_touches_gadgetIntV_iff addr q _).mpr (Or.inl ⟨rfl, rfl⟩)
        · rintro ⟨⟨hnot_in, _⟩, hp_mem⟩
          exact ⟨hp_mem, hnot_in⟩
      have hSin :
          (S.filter (IsPlayerInGadget addr q)).card =
            ((univ : Finset (Fin 5)).filter fun r' : Fin 5 ↦
              (eprof.getD r'.1 []).contains (9 + r.1)).card := by
        let emb : Fin 5 ↪ PosPlayer t :=
          ⟨PosPlayer.chord addr q, fun r₁ r₂ h_eq ↦ by injection h_eq⟩
        have himg :
            S.filter (IsPlayerInGadget addr q) =
              ((univ : Finset (Fin 5)).filter fun r' : Fin 5 ↦
                (eprof.getD r'.1 []).contains (9 + r.1)).map emb := by
          ext p
          simp only [S, mem_filter, mem_univ, true_and, mem_map, emb]
          constructor
          · rintro ⟨hp_mem, hin_p⟩
            have hp_ed : directEdge (.chord addr q r) ∈ (σ p).1.edges :=
              (G.mem_pathEdgeFinset _ _).mp hp_mem
            have hnot_seg : ∀ seg' : Fin 9,
                ¬ edgeTouches (segIntV addr q seg') (directEdge (.chord addr q r)) := by
              intro seg'
              rw [directEdge_touches_segIntV_iff]
              rintro ⟨_, hlt, _⟩; omega
            cases p with
            | roof => cases hin_p
            | chord a' q' r' =>
              rcases hin_p with ⟨ha', hq'⟩ | ⟨seg', sub', hu⟩
              · subst a'; subst q'
                refine ⟨r', ?_, rfl⟩
                rw [heprof_get r', List.contains_iff_mem]
                exact ((hvp_spec r').2.2.1 r).mpr hp_ed
              · exfalso
                have hch : addr.1.1 + 1 < t := by
                  rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a'.1.2
                have hsub_ch := (isUnderStep_iff_childAddr addr hch (q, seg', sub') a').mp hu
                have hconf := (hchild q seg' sub' hch).confined (.chord a' q' r') hsub_ch _ hp_ed
                have hseg : edgeTouches (segIntV addr q seg') (directEdge (.chord addr q r)) := by
                  rcases hconf with ⟨v, hv_c, hv_e⟩
                  exact ⟨v, subCellIntV_subset_segIntV addr q seg' sub'
                    (by simpa only [subCellIntV, hch, ↓reduceDIte] using hv_c), hv_e⟩
                exact hnot_seg seg' hseg
            | floor a' q' seg' sub' =>
              exfalso
              rcases hin_p with ⟨ha', hq'⟩ | ⟨seg'', sub'', hu⟩
              · subst a'; subst q'
                exact hnot_seg seg'
                  (floor_confined_of_choice (hfloor q seg' sub') _ hp_ed)
              · have hch : addr.1.1 + 1 < t := by
                  rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a'.1.2
                have hsub_ch := (isUnderStep_iff_childAddr addr hch (q, seg'', sub'') a').mp hu
                have hconf := (hchild q seg'' sub'' hch).confined
                  (.floor a' q' seg' sub') hsub_ch _ hp_ed
                have hseg : edgeTouches (segIntV addr q seg'') (directEdge (.chord addr q r)) := by
                  rcases hconf with ⟨v, hv_c, hv_e⟩
                  exact ⟨v, subCellIntV_subset_segIntV addr q seg'' sub''
                    (by simpa only [subCellIntV, hch, ↓reduceDIte] using hv_c), hv_e⟩
                exact hnot_seg seg'' hseg
          · rintro ⟨r', hr', rfl⟩
            rw [heprof_get r', List.contains_iff_mem] at hr'
            exact ⟨(G.mem_pathEdgeFinset _ _).mpr (((hvp_spec r').2.2.1 r).mp hr'),
              Or.inl ⟨rfl, rfl⟩⟩
        rw [himg, card_map]
      have hlist4 :
          (eprof.filter fun p ↦ p.contains (9 + r.1)).length =
            ((univ : Finset (Fin 5)).filter fun r' : Fin 5 ↦
              (eprof.getD r'.1 []).contains (9 + r.1)).card := by
        simpa only [eprof, List.map] using
          list_filter_five_eq_card (L0 := edgesOfVPath (vp 0))
            (L1 := edgesOfVPath (vp 1)) (L2 := edgesOfVPath (vp 2))
            (L3 := edgesOfVPath (vp 3)) (L4 := edgesOfVPath (vp 4)) (9 + r.1)
      have hnot_lt7 : ¬ (9 + r.1 < 9) := by omega
      rw [← hsplit, hSin, ← hlist4, hSout, hext_ch r]
      simp only [edgeLoadIn, hnot_lt7, ↓reduceIte, zero_add]
    refine ⟨hch_load, ?_⟩
    -- Macro-path payment lower bound for any gadget-confined sub-path `P` of `σ player`.
    intro player u_s u_t P hnot_child_player hP_ed
    obtain ⟨_, _, hP_ch, hP_seg⟩ :=
      projectGadgetPath_spec addr q P (fun e he ↦ (hP_ed e he).2)
    set pr := edgesOfVPath (projectGadgetPath addr q P)
    let macroSet (m : Nat) : Finset (Sym2 (PosVertex t)) :=
      if hm7 : m < 9 then
        (G.pathEdgeFinset (σ player)).filter (edgeTouches (segIntV addr q ⟨m, hm7⟩))
      else if hm11 : m < 14 then
        (G.pathEdgeFinset (σ player)).filter
          (fun e ↦ e = directEdge (.chord addr q ⟨m - 9, by omega⟩))
      else ∅
    have hmacro_sub : ∀ m ∈ pr.toFinset,
        macroSet m ⊆ (G.pathEdgeFinset (σ player)).filter (edgeTouches (gadgetIntV addr q)) := by
      intro m _ e he
      dsimp only [macroSet] at he
      split_ifs at he with hm7 hm11
      · rw [mem_filter] at he ⊢
        rcases he.2 with ⟨v, hv_s, hv_e⟩
        exact ⟨he.1, v, segIntV_subset_gadgetIntV addr q ⟨m, hm7⟩ hv_s, hv_e⟩
      · rw [mem_filter] at he ⊢
        rcases he with ⟨he1, rfl⟩
        exact ⟨he1, (directEdge_touches_gadgetIntV_iff addr q _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
      · cases notMem_empty e he
    have hmacro_disj :
        Set.PairwiseDisjoint (pr.toFinset : Set Nat) macroSet := by
      intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun, macroSet]
      rw [Finset.disjoint_left]
      intro e he1 he2
      split_ifs at he1 with h1_7 h1_11 <;> split_ifs at he2 with h2_7 h2_11
      · rw [mem_filter] at he1 he2
        have hseg_ne : (⟨m₁, h1_7⟩ : Fin 9) ≠ ⟨m₂, h2_7⟩ := fun h_eq ↦
          hne (congrArg Fin.val h_eq)
        exact edgeTouches_segIntV_disjoint addr q hseg_ne
          (Walk.edges_subset_edgeSet (σ player).1 ((G.mem_pathEdgeFinset _ _).mp he1.1))
          he1.2 he2.2
      · rw [mem_filter] at he1 he2
        rw [he2.2, directEdge_touches_segIntV_iff] at he1
        rcases he1.2 with ⟨_, hlt, _⟩; omega
      · exact notMem_empty e he2
      · rw [mem_filter] at he1 he2
        rw [he1.2, directEdge_touches_segIntV_iff] at he2
        rcases he2.2 with ⟨_, hlt, _⟩; omega
      · rw [mem_filter] at he1 he2
        have heq_ch := directEdge_injective (he1.2.symm.trans he2.2)
        injection heq_ch with _ _ hr_eq
        have hv := congrArg Fin.val hr_eq
        dsimp only at hv; omega
      · exact notMem_empty e he2
      · exact notMem_empty e he1
      · exact notMem_empty e he1
      · exact notMem_empty e he1
    -- Per-macro-edge cost bound: `scaleQ * (xParam ε m / edgeLoadIn eprof ex h m) ≤ ∑ e' ∈ macroSet m, ...`
    have hper_m : ∀ m ∈ pr.toFinset,
        scaleQ * (xParam ε m / (edgeLoadIn eprof ex h m : ℝ)) ≤
          ∑ e' ∈ macroSet m, G.cost e' / (G.edgeLoad σ e' : ℝ) := by
      intro m hm_fin
      have hm_mem : m ∈ pr := List.mem_toFinset.mp hm_fin
      have hm_lt11 : m < 14 := mem_edgesOfVPath_lt hm_mem
      by_cases hm7 : m < 9
      · -- Floor segment `seg = ⟨m, hm7⟩`: sum across its 6 disjoint sub-cells `sub : Fin 6`!
        let seg : Fin 9 := ⟨m, hm7⟩
        have hseg_touch : ∃ e ∈ P.1.edges, edgeTouches (segIntV addr q seg) e :=
          (hP_seg seg).mp hm_mem
        have hTT_seg := isTwoTerminal_segIntV addr q seg
        obtain ⟨Q_seg, hQseg_ed, _⟩ :=
          hTT_seg.extract_crossing P
            (gadgetVert_notMem_segIntV addr q q u_s seg)
            (gadgetVert_notMem_segIntV addr q q u_t seg) hseg_touch
        let inCell (sub : Fin 6) (e : Sym2 (PosVertex t)) : Prop :=
          e = directEdge (.floor addr q seg sub) ∨ edgeTouches (subCellIntV addr q seg sub) e
        let _ : ∀ sub e, Decidable (inCell sub e) := fun _ _ ↦ by unfold inCell; infer_instance
        -- Upper bound `≤ edgeLoadIn eprof ex h m` on players outside `child_sub` touching cell `sub`.
        have hcell_players_le :
            ∀ (sub : Fin 6) (Cand : Finset (PosPlayer t)),
              (∀ p ∈ Cand,
                (¬ ∃ hch : addr.1.1 + 1 < t,
                  IsPlayerInBlock (childAddr addr hch (q, seg, sub)) p) ∧
                ∃ ep ∈ (σ p).1.edges, inCell sub ep) →
              Cand.card ≤ edgeLoadIn eprof ex h m := by
          intro sub Cand hCand
          set F_sub := PosPlayer.floor addr q seg sub
          -- Partition `Cand` into `{F_sub}`, internal chords of `(addr, q)` touching `seg`, and `ExtQ` touching `seg`.
          let C_fl : Finset (PosPlayer t) := {F_sub}
          let C_ch : Finset (PosPlayer t) :=
            ((univ : Finset (Fin 5)).filter fun r' : Fin 5 ↦
              (eprof.getD r'.1 []).contains m).image (PosPlayer.chord addr q)
          let C_ext : Finset (PosPlayer t) :=
            ExtQ.filter fun p ↦ ∃ ep ∈ (σ p).1.edges, edgeTouches (segIntV addr q seg) ep
          have hCand_sub : Cand ⊆ C_fl ∪ C_ch ∪ C_ext := by
            intro p hp
            obtain ⟨hnot_c_p, ep, hep_ed, hep_cell⟩ := hCand p hp
            have hep_seg : edgeTouches (segIntV addr q seg) ep := by
              rcases hep_cell with rfl | htc
              · exact (directEdge_touches_segIntV_iff addr q seg F_sub).mpr
                  (Or.inl ⟨rfl, rfl, rfl⟩)
              · rcases htc with ⟨v, hv_c, hv_e⟩
                exact ⟨v, subCellIntV_subset_segIntV addr q seg sub hv_c, hv_e⟩
            by_cases hin_g : IsPlayerInGadget addr q p
            · apply mem_union_left
              cases p with
              | roof => cases hin_g
              | chord a' q' r' =>
                rcases hin_g with ⟨ha', hq'⟩ | ⟨seg', sub', hu⟩
                · subst a'; subst q'
                  apply mem_union_right
                  rw [mem_image]
                  refine ⟨r', ?_, rfl⟩
                  rw [mem_filter, heprof_get r', List.contains_iff_mem]
                  exact ⟨mem_univ _, ((hvp_spec r').2.2.2 seg).mpr ⟨ep, hep_ed, hep_seg⟩⟩
                · exfalso
                  have hch : addr.1.1 + 1 < t := by
                    rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a'.1.2
                  have hsub_ch := (isUnderStep_iff_childAddr addr hch (q, seg', sub') a').mp hu
                  have hconf := (hchild q seg' sub' hch).confined
                    (.chord a' q' r') hsub_ch _ hep_ed
                  by_cases hss : seg' = seg ∧ sub' = sub
                  · rcases hss with ⟨hseg', hsub'⟩
                    subst seg'; subst sub'
                    exact hnot_c_p ⟨hch, hsub_ch⟩
                  · have hconf_cell : edgeTouches (subCellIntV addr q seg' sub') ep := by
                      simpa only [subCellIntV, hch, ↓reduceDIte] using hconf
                    have hedge : ep ∈ (posGraph t).edgeSet :=
                      Walk.edges_subset_edgeSet (σ _).1 hep_ed
                    by_cases hseg_eq : seg' = seg
                    · subst seg'
                      have hsub_ne : sub' ≠ sub := fun h_eq ↦ hss ⟨rfl, h_eq⟩
                      rcases hep_cell with rfl | htc
                      · rw [directEdge_touches_subCellIntV_iff] at hconf_cell
                        rcases hconf_cell with ⟨_, hle, _⟩
                        dsimp only [childAddr] at hle; omega
                      · exact edgeTouches_subCellIntV_disjoint addr q seg hsub_ne
                          hedge hconf_cell htc
                    · have hconf_seg : edgeTouches (segIntV addr q seg') ep := by
                        rcases hconf_cell with ⟨v, hv_c, hv_e⟩
                        exact ⟨v, subCellIntV_subset_segIntV addr q seg' sub' hv_c, hv_e⟩
                      exact edgeTouches_segIntV_disjoint addr q hseg_eq hedge hconf_seg hep_seg
              | floor a' q' seg' sub' =>
                rcases hin_g with ⟨ha', hq'⟩ | ⟨seg'', sub'', hu⟩
                · subst a'; subst q'
                  by_cases hss : seg' = seg ∧ sub' = sub
                  · rcases hss with ⟨hseg', hsub'⟩
                    subst seg'; subst sub'
                    exact mem_union_left _ (mem_singleton_self _)
                  · exfalso
                    have hedge : ep ∈ (posGraph t).edgeSet :=
                      Walk.edges_subset_edgeSet (σ _).1 hep_ed
                    by_cases hseg_eq : seg' = seg
                    · subst seg'
                      have hsub_ne : sub' ≠ sub := fun h_eq ↦ hss ⟨rfl, h_eq⟩
                      rcases hfloor q seg sub' with hdir' | ⟨hch, hch_ed⟩
                      · have hsing : (σ (.floor addr q seg sub')).1.edges =
                            [directEdge (.floor addr q seg sub')] :=
                          isPath_edges_eq_singleton_of_mem (σ _)
                            ((G.mem_pathEdgeFinset _ _).mp hdir')
                        rw [hsing, List.mem_singleton] at hep_ed
                        subst hep_ed
                        rcases hep_cell with heq_d | htc
                        · exact hsub_ne (by cases directEdge_injective heq_d; rfl)
                        · rw [directEdge_touches_subCellIntV_iff] at htc
                          rcases htc with ⟨_, hle, _⟩; dsimp only [childAddr] at hle; omega
                      · have hconf_cell : edgeTouches (subCellIntV addr q seg sub') ep := by
                          simpa only [subCellIntV, hch, ↓reduceDIte] using hch_ed ep hep_ed
                        rcases hep_cell with rfl | htc
                        · rw [directEdge_touches_subCellIntV_iff] at hconf_cell
                          rcases hconf_cell with ⟨_, hle, _⟩; dsimp only [childAddr] at hle; omega
                        · exact edgeTouches_subCellIntV_disjoint addr q seg hsub_ne
                            hedge hconf_cell htc
                    · exact edgeTouches_segIntV_disjoint addr q hseg_eq hedge
                        (floor_confined_of_choice (hfloor q seg' sub') ep hep_ed) hep_seg
                · exfalso
                  have hch : addr.1.1 + 1 < t := by
                    rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a'.1.2
                  have hsub_ch := (isUnderStep_iff_childAddr addr hch (q, seg'', sub'') a').mp hu
                  have hconf := (hchild q seg'' sub'' hch).confined
                    (.floor a' q' seg' sub') hsub_ch _ hep_ed
                  by_cases hss : seg'' = seg ∧ sub'' = sub
                  · rcases hss with ⟨hseg'', hsub''⟩
                    subst seg''; subst sub''
                    exact hnot_c_p ⟨hch, hsub_ch⟩
                  · have hconf_cell : edgeTouches (subCellIntV addr q seg'' sub'') ep := by
                      simpa only [subCellIntV, hch, ↓reduceDIte] using hconf
                    have hedge : ep ∈ (posGraph t).edgeSet :=
                      Walk.edges_subset_edgeSet (σ _).1 hep_ed
                    by_cases hseg_eq : seg'' = seg
                    · subst seg''
                      have hsub_ne : sub'' ≠ sub := fun h_eq ↦ hss ⟨rfl, h_eq⟩
                      rcases hep_cell with rfl | htc
                      · rw [directEdge_touches_subCellIntV_iff] at hconf_cell
                        rcases hconf_cell with ⟨_, hle, _⟩; dsimp only [childAddr] at hle; omega
                      · exact edgeTouches_subCellIntV_disjoint addr q seg hsub_ne
                          hedge hconf_cell htc
                    · have hconf_seg : edgeTouches (segIntV addr q seg'') ep := by
                        rcases hconf_cell with ⟨v, hv_c, hv_e⟩
                        exact ⟨v, subCellIntV_subset_segIntV addr q seg'' sub'' hv_c, hv_e⟩
                      exact edgeTouches_segIntV_disjoint addr q hseg_eq hedge hconf_seg hep_seg
            · apply mem_union_right
              dsimp only [C_ext]
              rw [mem_filter]
              refine ⟨?_, ep, hep_ed, hep_seg⟩
              dsimp only [ExtQ]
              rw [gadgetExtPlayers, mem_filter]
              rcases hep_seg with ⟨v, hv_s, hv_e⟩
              exact ⟨mem_univ _, hin_g, ep, hep_ed, v,
                segIntV_subset_gadgetIntV addr q seg hv_s, hv_e⟩
          have hcard_fl : C_fl.card = 1 := card_singleton F_sub
          have hcard_ch : C_ch.card = (eprof.filter fun p ↦ p.contains m).length := by
            rw [card_image_of_injective _ (fun r₁ r₂ h_eq ↦ by injection h_eq)]
            simpa only [eprof, List.map] using
              (list_filter_five_eq_card (L0 := edgesOfVPath (vp 0))
                (L1 := edgesOfVPath (vp 1)) (L2 := edgesOfVPath (vp 2))
                (L3 := edgesOfVPath (vp 3)) (L4 := edgesOfVPath (vp 4)) m).symm
          have hcard_ext : C_ext.card ≤ if ex.contains m then h else 0 := hext_seg seg
          calc Cand.card
              ≤ (C_fl ∪ C_ch ∪ C_ext).card := card_le_card hCand_sub
            _ ≤ (C_fl ∪ C_ch).card + C_ext.card := card_union_le _ _
            _ ≤ C_fl.card + C_ch.card + C_ext.card := by
                have := card_union_le C_fl C_ch; omega
            _ ≤ 1 + (eprof.filter fun p ↦ p.contains m).length +
                  (if ex.contains m then h else 0) := by
                rw [hcard_fl, hcard_ch]; omega
            _ = edgeLoadIn eprof ex h m := by
                simp only [edgeLoadIn, hm7, ↓reduceIte]
        -- Each of the 6 sub-cells `sub : Fin 6` contributes `≥ (scaleQ / 6) * xParam ε m / edgeLoadIn ...`
        have hper_sub : ∀ sub : Fin 6,
            (scaleQ / 6) * (xParam ε m / (edgeLoadIn eprof ex h m : ℝ)) ≤
              ∑ e' ∈ (macroSet m).filter (inCell sub),
                G.cost e' / (G.edgeLoad σ e' : ℝ) := by
          intro sub
          set F_sub := PosPlayer.floor addr q seg sub
          have h0_L : gadgetVert addr q seg.castSucc ∈ subCellLeftSet addr q seg sub := by
            rw [← subVert_zero, subVert_mem_subCellLeftSet_iff]; omega
          have h6_notL : gadgetVert addr q seg.succ ∉ subCellLeftSet addr q seg sub := by
            rw [← subVert_six, subVert_mem_subCellLeftSet_iff]; omega
          have hcross_sub := walk_crosses_subCell addr q seg sub Q_seg.1
            (fun e he ↦ (hQseg_ed e he).2) h0_L h6_notL
          have hc_sub_eq : playerEdgeCost ε F_sub = (scaleQ / 6) * xParam ε m := by
            dsimp only [F_sub, playerEdgeCost, scaleQ, seg]
            have ha_ne : alphaParam ε ≠ 0 := ha_pos.ne'
            field_simp [ha_ne]
            ring
          have hc_sub_pos : 0 < (scaleQ / 6) * xParam ε m := by
            rw [← hc_sub_eq]; exact playerEdgeCost_pos h0 h1 F_sub
          rcases hcross_sub with hd_sub | ⟨ec, hec_Q, htc_sub⟩
          · -- Direct sub-edge `directEdge F_sub` is traversed!
            have hd_in_P : directEdge F_sub ∈ (σ player).1.edges :=
              (hP_ed _ (hQseg_ed _ hd_sub).1).1
            have hload_le : G.edgeLoad σ (directEdge F_sub) ≤ edgeLoadIn eprof ex h m := by
              apply hcell_players_le sub
              intro p hp
              rw [mem_filter] at hp
              have hp_ed : directEdge F_sub ∈ (σ p).1.edges := (G.mem_pathEdgeFinset _ _).mp hp.2
              refine ⟨?_, directEdge F_sub, hp_ed, Or.inl rfl⟩
              rintro ⟨hch, hp_in_c⟩
              have hconf := (hchild q seg sub hch).confined p hp_in_c _ hp_ed
              rw [directEdge_touches_blockIntV_iff] at hconf
              rcases hconf with ⟨hle, _⟩; dsimp only [childAddr] at hle; omega
            have hload_pos : 0 < G.edgeLoad σ (directEdge F_sub) :=
              G.edgeLoad_pos_of_mem ((G.mem_pathEdgeFinset _ _).mpr hd_in_P)
            have hd_mem_filt : directEdge F_sub ∈ (macroSet m).filter (inCell sub) := by
              rw [mem_filter]
              refine ⟨?_, Or.inl rfl⟩
              dsimp only [macroSet]
              simp only [hm7, ↓reduceDIte, mem_filter]
              exact ⟨(G.mem_pathEdgeFinset _ _).mpr hd_in_P,
                (directEdge_touches_segIntV_iff addr q seg F_sub).mpr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
            calc (scaleQ / 6) * (xParam ε m / (edgeLoadIn eprof ex h m : ℝ))
                = ((scaleQ / 6) * xParam ε m) / (edgeLoadIn eprof ex h m : ℝ) := by ring
              _ ≤ G.cost (directEdge F_sub) / (G.edgeLoad σ (directEdge F_sub) : ℝ) := by
                  rw [posGame_cost_directEdge h0 h1 F_sub, hc_sub_eq]
                  exact div_le_div_of_nonneg_left hc_sub_pos.le
                    (Nat.cast_pos.mpr hload_pos) (by exact_mod_cast hload_le)
              _ ≤ ∑ e' ∈ (macroSet m).filter (inCell sub),
                    G.cost e' / (G.edgeLoad σ e' : ℝ) :=
                  single_le_sum (fun e' _ ↦ div_nonneg (G.cost_nonneg e') (Nat.cast_nonneg _))
                    hd_mem_filt
          · -- Child under-block `child_sub` is crossed!
            unfold subCellIntV at htc_sub
            split_ifs at htc_sub with hch
            · set child_s := childAddr addr hch (q, seg, sub)
              have hec_pl : ec ∈ (σ player).1.edges := (hP_ed _ (hQseg_ed _ hec_Q).1).1
              have hpl_ext : player ∈ extPlayers h0 h1 σ child_s := by
                rw [extPlayers, mem_filter]
                exact ⟨mem_univ _, fun h_in ↦ hnot_child_player ⟨seg, sub, hch, h_in⟩,
                  ec, hec_pl, htc_sub⟩
              have hext_le : (extPlayers h0 h1 σ child_s).card ≤ edgeLoadIn eprof ex h m := by
                apply hcell_players_le sub
                intro p hp
                rw [extPlayers, mem_filter] at hp
                obtain ⟨_, hnot_in_c, ep, hep_ed, hep_tc⟩ := hp
                refine ⟨?_, ep, hep_ed, Or.inr (by simpa only [subCellIntV, hch, ↓reduceDIte] using hep_tc)⟩
                rintro ⟨hch', hin'⟩
                exact hnot_in_c hin'
              have hext_pos : 0 < (extPlayers h0 h1 σ child_s).card :=
                card_pos.mpr ⟨player, hpl_ext⟩
              have hgt_c := (hchild q seg sub hch).ext_cost_gt player hpl_ext
              have hscale_c : blockScale ε child_s = (scaleQ / 6) * xParam ε m := by
                rw [blockScale_child, ← hc_sub_eq]
                rfl
              have hsub_filt :
                  (G.pathEdgeFinset (σ player)).filter (edgeTouches (blockIntV child_s)) ⊆
                    (macroSet m).filter (inCell sub) := by
                intro e' he'
                rw [mem_filter] at he' ⊢
                have hcell' : edgeTouches (subCellIntV addr q seg sub) e' := by
                  simpa only [subCellIntV, hch, ↓reduceDIte] using he'.2
                refine ⟨?_, Or.inr hcell'⟩
                dsimp only [macroSet]
                simp only [hm7, ↓reduceDIte, mem_filter]
                rcases hcell' with ⟨v, hv_c, hv_e⟩
                exact ⟨he'.1, v, subCellIntV_subset_segIntV addr q seg sub hv_c, hv_e⟩
              calc (scaleQ / 6) * (xParam ε m / (edgeLoadIn eprof ex h m : ℝ))
                  = ((scaleQ / 6) * xParam ε m) / (edgeLoadIn eprof ex h m : ℝ) := by ring
                _ ≤ blockScale ε child_s / ((extPlayers h0 h1 σ child_s).card : ℝ) := by
                    rw [hscale_c]
                    exact div_le_div_of_nonneg_left hc_sub_pos.le
                      (Nat.cast_pos.mpr hext_pos) (by exact_mod_cast hext_le)
                _ ≤ ∑ e' ∈ (G.pathEdgeFinset (σ player)).filter (edgeTouches (blockIntV child_s)),
                      G.cost e' / (G.edgeLoad σ e' : ℝ) := hgt_c.le
                _ ≤ ∑ e' ∈ (macroSet m).filter (inCell sub),
                      G.cost e' / (G.edgeLoad σ e' : ℝ) :=
                    sum_le_sum_of_subset_of_nonneg hsub_filt
                      (fun e' _ _ ↦ div_nonneg (G.cost_nonneg e') (Nat.cast_nonneg _))
            · simp [edgeTouches] at htc_sub
        have hsub_disj :
            Set.PairwiseDisjoint ((univ : Finset (Fin 6)) : Set (Fin 6))
              (fun sub ↦ (macroSet m).filter (inCell sub)) := by
          intro s₁ _ s₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro e' he1 he2
          rw [mem_filter] at he1 he2
          have hm_mem1 : e' ∈ G.pathEdgeFinset (σ player) := by
            dsimp only [macroSet] at he1
            simp only [hm7, ↓reduceDIte, mem_filter] at he1
            exact he1.1.1
          have hedge : e' ∈ (posGraph t).edgeSet :=
            Walk.edges_subset_edgeSet (σ player).1 ((G.mem_pathEdgeFinset _ _).mp hm_mem1)
          rcases he1.2 with rfl | ht1 <;> rcases he2.2 with heq2 | ht2
          · exact hne (by cases directEdge_injective heq2; rfl)
          · rw [directEdge_touches_subCellIntV_iff] at ht2
            rcases ht2 with ⟨_, hle, _⟩; dsimp only [childAddr] at hle; omega
          · rw [heq2, directEdge_touches_subCellIntV_iff] at ht1
            rcases ht1 with ⟨_, hle, _⟩; dsimp only [childAddr] at hle; omega
          · exact edgeTouches_subCellIntV_disjoint addr q seg hne hedge ht1 ht2
        have hbi_m :
            (univ : Finset (Fin 6)).biUnion (fun sub ↦ (macroSet m).filter (inCell sub)) ⊆
              macroSet m := by
          intro e' he'
          rw [mem_biUnion] at he'
          rcases he' with ⟨_, _, hf⟩
          exact (mem_filter.mp hf).1
        calc scaleQ * (xParam ε m / (edgeLoadIn eprof ex h m : ℝ))
            = ∑ _ : Fin 6, (scaleQ / 6) * (xParam ε m / (edgeLoadIn eprof ex h m : ℝ)) := by
                simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
                ring
          _ ≤ ∑ sub : Fin 6, ∑ e' ∈ (macroSet m).filter (inCell sub),
                G.cost e' / (G.edgeLoad σ e' : ℝ) :=
              sum_le_sum (fun sub _ ↦ hper_sub sub)
          _ = ∑ e' ∈ (univ : Finset (Fin 6)).biUnion (fun sub ↦ (macroSet m).filter (inCell sub)),
                G.cost e' / (G.edgeLoad σ e' : ℝ) :=
              (sum_biUnion hsub_disj).symm
          _ ≤ ∑ e' ∈ macroSet m, G.cost e' / (G.edgeLoad σ e' : ℝ) :=
              sum_le_sum_of_subset_of_nonneg hbi_m
                (fun e' _ _ ↦ div_nonneg (G.cost_nonneg e') (Nat.cast_nonneg _))
      · -- Direct chord macro-edge `9 ≤ m < 14`: `r = ⟨m - 9, _⟩`!
        let r : Fin 5 := ⟨m - 9, by omega⟩
        have hm_eq : m = 9 + r.1 := by dsimp only [r]; omega
        have hch_in_P : directEdge (.chord addr q r) ∈ P.1.edges := by
          apply (hP_ch r).mp
          rwa [← hm_eq]
        have hch_in_pl : directEdge (.chord addr q r) ∈ G.pathEdgeFinset (σ player) :=
          (G.mem_pathEdgeFinset _ _).mpr (hP_ed _ hch_in_P).1
        have hmacro_eq : macroSet m = {directEdge (.chord addr q r)} := by
          dsimp only [macroSet]
          simp only [hm7, hm_lt11, ↓reduceDIte]
          ext e'
          simp only [mem_filter, mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hch_in_pl, h⟩⟩
        rw [hmacro_eq, sum_singleton, posGame_cost_directEdge h0 h1 (.chord addr q r),
          hch_load r, ← hm_eq]
        dsimp only [playerEdgeCost, scaleQ, r]
        have hm_sub : 9 + (m - 9) = m := by omega
        rw [hm_sub]
        apply le_of_eq
        ring
    have hbi_all :
        pr.toFinset.biUnion macroSet ⊆
          (G.pathEdgeFinset (σ player)).filter (edgeTouches (gadgetIntV addr q)) := by
      intro e' he'
      rw [mem_biUnion] at he'
      rcases he' with ⟨m, hm, hmem⟩
      exact hmacro_sub m hm hmem
    calc scaleQ * ∑ m ∈ pr.toFinset, xParam ε m / (edgeLoadIn eprof ex h m : ℝ)
        = ∑ m ∈ pr.toFinset, scaleQ * (xParam ε m / (edgeLoadIn eprof ex h m : ℝ)) := by
            rw [Finset.mul_sum]
      _ ≤ ∑ m ∈ pr.toFinset, ∑ e' ∈ macroSet m, G.cost e' / (G.edgeLoad σ e' : ℝ) :=
          sum_le_sum hper_m
      _ = ∑ e' ∈ pr.toFinset.biUnion macroSet, G.cost e' / (G.edgeLoad σ e' : ℝ) :=
          (sum_biUnion hmacro_disj).symm
      _ ≤ ∑ e' ∈ (G.pathEdgeFinset (σ player)).filter (edgeTouches (gadgetIntV addr q)),
            G.cost e' / (G.edgeLoad σ e' : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hbi_all
            (fun e' _ _ ↦ div_nonneg (G.cost_nonneg e') (Nat.cast_nonneg _))
  -- Helper ruling out any `r < 5` chord deviation witness using `hNash`.
  have hno_dev_witness :
      ∀ (ex : List Nat),
        (∀ r : Fin 5, G.edgeLoad σ (directEdge (.chord addr q r)) =
          edgeLoadIn eprof ex h (9 + r.1)) →
        (∀ (r : Fin 5),
          scaleQ * ∑ m ∈ (eprof.getD r.1 []).toFinset,
              xParam ε m / (edgeLoadIn eprof ex h m : ℝ) ≤
            G.playerCost σ (.chord addr q r)) →
        ¬ ∃ r < 5,
            (9 + r) ∉ eprof.getD r [] ∧
            xParam ε (9 + r) / ((edgeLoadIn eprof ex h (9 + r) : ℝ) + 1) <
              ∑ m ∈ (eprof.getD r []).toFinset, xParam ε m / (edgeLoadIn eprof ex h m : ℝ) := by
    intro ex hch_load hch_pay ⟨r_nat, hr_lt, hnot_mem, hstrict⟩
    let r : Fin 5 := ⟨r_nat, hr_lt⟩
    set Cr := PosPlayer.chord addr q r
    have hnot_dir : directEdge Cr ∉ G.pathEdgeFinset (σ Cr) := by
      intro hmem
      have hm_ed : directEdge Cr ∈ (σ Cr).1.edges := (G.mem_pathEdgeFinset _ _).mp hmem
      have hm_vp : (9 + r.1) ∈ edgesOfVPath (vp r) := ((hvp_spec r).2.2.1 r).mpr hm_ed
      rw [← heprof_get r] at hm_vp
      exact hnot_mem hm_vp
    have hadj_Cr : G.graph.Adj (G.src Cr) (G.dst Cr) := posGraph_adj_directEdge Cr
    have hdev_eq := G.playerCost_update_singleEdge_of_notMem σ Cr hadj_Cr hnot_dir
    have hcost_Cr : G.cost s(G.src Cr, G.dst Cr) = scaleQ * xParam ε (9 + r_nat) := by
      change G.cost (directEdge Cr) = _
      rw [posGame_cost_directEdge h0 h1 Cr]
      dsimp only [Cr, r, playerEdgeCost, scaleQ]
      ring
    have hload_Cr : G.edgeLoad σ s(G.src Cr, G.dst Cr) = edgeLoadIn eprof ex h (9 + r_nat) :=
      hch_load r
    rw [hcost_Cr, hload_Cr] at hdev_eq
    have hpay_ge := hch_pay r
    dsimp only [r] at hpay_ge
    have hmul_lt :
        scaleQ * (xParam ε (9 + r_nat) / ((edgeLoadIn eprof ex h (9 + r_nat) : ℝ) + 1)) <
          scaleQ * ∑ m ∈ (eprof.getD r_nat []).toFinset,
            xParam ε m / (edgeLoadIn eprof ex h m : ℝ) :=
      mul_lt_mul_of_pos_left hstrict hscaleQ_pos
    have hnash_Cr := hNash Cr (G.singleEdgePath hadj_Cr)
    dsimp only [Cr, r] at hnash_Cr hdev_eq
    rw [mul_div_assoc] at hdev_eq
    linarith
  have hch_not_child : ∀ r : Fin 5,
      ¬ ∃ seg sub, ∃ hch : addr.1.1 + 1 < t,
        IsPlayerInBlock (childAddr addr hch (q, seg, sub)) (.chord addr q r) := by
    intro r ⟨_, _, hch, hle, _⟩
    dsimp only [childAddr] at hle; omega
  -- Prove both clauses (1: `ExtQ = ∅`, 2: `p ∈ ExtQ`)!
  refine ⟨?_, ?_⟩
  · intro hempty
    have hh0 : h = 0 := by simp [h, hempty]
    obtain ⟨hch_load0, hmacro0⟩ := hcore []
      (fun r ↦ by simp [hempty])
      (fun seg ↦ by simp [hempty])
    have hch_pay0 : ∀ r : Fin 5,
        scaleQ * ∑ m ∈ (eprof.getD r.1 []).toFinset,
            xParam ε m / (edgeLoadIn eprof [] h m : ℝ) ≤
          G.playerCost σ (.chord addr q r) := by
      intro r
      rw [heprof_get r]
      have hle := hmacro0 (.chord addr q r) (Pch r) (hch_not_child r)
        (fun e he ↦ ⟨he, hchord_q r e he⟩)
      exact hle.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun e _ _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _)))
    have hg0 := gadget_h0_equilibrium h0 h1 (vp := vp)
      (fun r ↦ (hvp_spec r).1) (fun r ↦ (hvp_spec r).2.1) hvp_prop
    dsimp only at hg0
    rw [← hh0] at hg0
    rcases hg0 with heprof_eq | hdev0
    · intro r
      apply (G.mem_pathEdgeFinset _ _).mpr
      apply ((hvp_spec r).2.2.1 r).mp
      rw [← heprof_get r]
      dsimp only [eprof]
      rw [heprof_eq]
      fin_cases r <;> decide
    · exact False.elim (hno_dev_witness [] hch_load0 hch_pay0 hdev0)
  · intro p₀ hp₀
    have hh_pos : 1 ≤ h := Finset.card_pos.mpr ⟨p₀, hp₀⟩
    obtain ⟨Q_ext, hQ_all⟩ := gadgetExtPlayers_common_crossing h0 h1 hNash addr q hp₀
    let vex := projectGadgetPath addr q Q_ext
    let ex := edgesOfVPath vex
    have hvex_spec := projectGadgetPath_spec addr q Q_ext (fun e he ↦ ((hQ_all p₀ hp₀).1 e he).2)
    have hext_ch : ∀ r : Fin 5,
        (ExtQ.filter fun p ↦ directEdge (.chord addr q r) ∈ G.pathEdgeFinset (σ p)).card =
          if ex.contains (9 + r.1) then h else 0 := by
      intro r
      by_cases hcont : ex.contains (9 + r.1) = true
      · simp only [hcont, ↓reduceIte]
        have hmem_Q : directEdge (.chord addr q r) ∈ Q_ext.1.edges :=
          (hvex_spec.2.2.1 r).mp (List.contains_iff_mem.mp hcont)
        have hfilt_eq :
            ExtQ.filter (fun p ↦ directEdge (.chord addr q r) ∈ G.pathEdgeFinset (σ p)) = ExtQ :=
          filter_eq_self.mpr fun p hp ↦
            (G.mem_pathEdgeFinset _ _).mpr (((hQ_all p hp).1 _ hmem_Q).1)
        rw [hfilt_eq]
      · simp only [hcont, Bool.false_eq_true, ↓reduceIte]
        have hnot_Q : directEdge (.chord addr q r) ∉ Q_ext.1.edges := fun hm ↦
          hcont (List.contains_iff_mem.mpr ((hvex_spec.2.2.1 r).mpr hm))
        rw [card_eq_zero, filter_eq_empty_iff]
        intro p hp hp_mem
        have hp_ed := (G.mem_pathEdgeFinset _ _).mp hp_mem
        have htouch_ch : edgeTouches (gadgetIntV addr q) (directEdge (.chord addr q r)) :=
          (directEdge_touches_gadgetIntV_iff addr q _).mpr (Or.inl ⟨rfl, rfl⟩)
        exact hnot_Q ((hQ_all p hp).2 _ hp_ed htouch_ch)
    have hext_seg : ∀ seg : Fin 9,
        (ExtQ.filter fun p ↦
          ∃ e ∈ (σ p).1.edges, edgeTouches (segIntV addr q seg) e).card ≤
          if ex.contains seg.1 then h else 0 := by
      intro seg
      by_cases hcont : ex.contains seg.1 = true
      · simp only [hcont, ↓reduceIte]
        exact card_filter_le ExtQ _
      · simp only [hcont, Bool.false_eq_true, ↓reduceIte]
        have hnot_seg : ¬ ∃ e ∈ Q_ext.1.edges, edgeTouches (segIntV addr q seg) e := fun hx ↦
          hcont (List.contains_iff_mem.mpr ((hvex_spec.2.2.2 seg).mpr hx))
        have hempty_f :
            ExtQ.filter (fun p ↦ ∃ e ∈ (σ p).1.edges, edgeTouches (segIntV addr q seg) e) = ∅ := by
          rw [filter_eq_empty_iff]
          intro p hp ⟨e, he_p, het_s⟩
          have het_g : edgeTouches (gadgetIntV addr q) e := by
            rcases het_s with ⟨v, hv_s, hv_e⟩
            exact ⟨v, segIntV_subset_gadgetIntV addr q seg hv_s, hv_e⟩
          exact hnot_seg ⟨e, (hQ_all p hp).2 e he_p het_g, het_s⟩
        rw [hempty_f, card_empty]
    obtain ⟨hch_load, hmacro⟩ := hcore ex hext_ch hext_seg
    have hch_pay : ∀ r : Fin 5,
        scaleQ * ∑ m ∈ (eprof.getD r.1 []).toFinset,
            xParam ε m / (edgeLoadIn eprof ex h m : ℝ) ≤
          G.playerCost σ (.chord addr q r) := by
      intro r
      rw [heprof_get r]
      have hle := hmacro (.chord addr q r) (Pch r) (hch_not_child r)
        (fun e he ↦ ⟨he, hchord_q r e he⟩)
      exact hle.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun e _ _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _)))
    have hvex_prop : ∀ r : Fin 5, vpathProper vex (vp r) = true :=
      fun r ↦ vpathProper_projectGadgetPath h0 h1 hNash addr q
        Q_ext (Pch r) (fun e he ↦ ((hQ_all p₀ hp₀).1 e he).1) (fun _ he ↦ he)
    have hgh := gadget_h_pos_bound h0 h1 hh_pos (vp := vp) (vex := vex)
      (fun r ↦ (hvp_spec r).1) hvex_spec.1 (fun r ↦ (hvp_spec r).2.1) hvex_spec.2.1
      hvp_prop hvex_prop
    dsimp only at hgh
    rcases hgh with hdev | hext_gt
    · exact False.elim (hno_dev_witness ex hch_load hch_pay hdev)
    · have hp₀_not_child :
          ¬ ∃ seg sub, ∃ hch : addr.1.1 + 1 < t,
            IsPlayerInBlock (childAddr addr hch (q, seg, sub)) p₀ := by
        rintro ⟨seg, sub, hch, hin_c⟩
        dsimp only [ExtQ] at hp₀
        rw [gadgetExtPlayers, mem_filter] at hp₀
        apply hp₀.2.1
        cases p₀ with
        | roof => cases hin_c
        | chord a' _ _ | floor a' _ _ _ =>
          exact Or.inr ⟨seg, sub, (isUnderStep_iff_childAddr addr hch (q, seg, sub) a').mpr hin_c⟩
      have hpay_p₀ := hmacro p₀ Q_ext hp₀_not_child (hQ_all p₀ hp₀).1
      have hscale_id :
          (blockScale ε addr / 6) / (h : ℝ) = scaleQ * (alphaParam ε / (h : ℝ)) := by
        dsimp only [scaleQ]
        have ha_ne : alphaParam ε ≠ 0 := ha_pos.ne'
        field_simp [ha_ne]
      calc (blockScale ε addr / 6) / (h : ℝ)
          = scaleQ * (alphaParam ε / (h : ℝ)) := hscale_id
        _ < scaleQ * ∑ m ∈ ex.toFinset, xParam ε m / (edgeLoadIn eprof ex h m : ℝ) :=
            mul_lt_mul_of_pos_left hext_gt hscaleQ_pos
        _ ≤ ∑ e ∈ (G.pathEdgeFinset (σ p₀)).filter (edgeTouches (gadgetIntV addr q)),
              G.cost e / (G.edgeLoad σ e : ℝ) := hpay_p₀

private lemma isPlayerInBlock_of_isPlayerInGadget {t : Nat} {addr : Addr t} {q : Fin 6}
    {p : PosPlayer t} (h : IsPlayerInGadget addr q p) :
    IsPlayerInBlock addr p := by
  cases p with
  | roof => cases h
  | chord a _ _ | floor a _ _ _ =>
    rcases h with ⟨ha, _⟩ | ⟨seg, sub, hu⟩
    · subst a; exact isSubAddr_refl addr
    · exact (isSubAddr_iff_eq_or_underStep addr a).mpr (Or.inr ⟨(q, seg, sub), hu⟩)

private lemma chord_verts_in_gadget {t : Nat} (addr : Addr t) (q : Fin 6) (r : Fin 5) :
    (playerSrc (.chord addr q r) ∈ gadgetIntV addr q ∨
      playerSrc (.chord addr q r) = gadgetVert addr q 0 ∨
      playerSrc (.chord addr q r) = gadgetVert addr q 9) ∧
    (playerDst (.chord addr q r) ∈ gadgetIntV addr q ∨
      playerDst (.chord addr q r) = gadgetVert addr q 0 ∨
      playerDst (.chord addr q r) = gadgetVert addr q 9) ∧
    (playerSrc (.chord addr q r) ∈ gadgetIntV addr q ∨
      playerDst (.chord addr q r) ∈ gadgetIntV addr q) := by
  have hgv : ∀ u : Fin 10,
      gadgetVert addr q u ∈ gadgetIntV addr q ∨
        gadgetVert addr q u = gadgetVert addr q 0 ∨
        gadgetVert addr q u = gadgetVert addr q 9 := by
    intro u
    rw [gadgetVert_eq_ite addr q u]
    split_ifs
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · left; rw [gadgetIntV, mem_filter]; exact ⟨mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨hgv (chordS r), hgv (chordT r), ?_⟩
  obtain ⟨m, hm | hm⟩ := chord_has_mainIntV addr q r
  · left; rw [hm, gadgetIntV, mem_filter]; exact ⟨mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
  · right; rw [hm, gadgetIntV, mem_filter]; exact ⟨mem_univ _, Or.inl ⟨rfl, rfl⟩⟩

/-- Chord non-increasingness at block `addr` assuming child `BlockInvariant` holds for all child
blocks under `addr` and floor sub-edge choice holds at `addr`. -/
theorem chord_confined_step {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    {σ : (posGame t ε h0 h1).Profile} (hNash : (posGame t ε h0 h1).IsPureNash σ)
    (addr : Addr t)
    (hchild : ∀ (q' : Fin 6) (seg' : Fin 9) (sub' : Fin 6) (hch : addr.1.1 + 1 < t),
      BlockInvariant h0 h1 σ (childAddr addr hch (q', seg', sub')))
    (hfloor : ∀ (q' : Fin 6) (seg' : Fin 9) (sub' : Fin 6),
      let F := PosPlayer.floor addr q' seg' sub'
      directEdge F ∈ (posGame t ε h0 h1).pathEdgeFinset (σ F) ∨
        ∃ hch : addr.1.1 + 1 < t,
          ∀ e ∈ (σ F).1.edges,
            edgeTouches (blockIntV (childAddr addr hch (q', seg', sub'))) e)
    (q₀ : Fin 6) (r₀ : Fin 5) :
    ∀ e ∈ (σ (.chord addr q₀ r₀)).1.edges, edgeTouches (gadgetIntV addr q₀) e := by
  let G := posGame t ε h0 h1
  set C₀ := PosPlayer.chord addr q₀ r₀
  by_contra hnot_all
  have hex_out₀ : ∃ e ∈ (σ C₀).1.edges, ¬ edgeTouches (gadgetIntV addr q₀) e := by
    by_contra hnone
    exact hnot_all fun e he ↦ Classical.not_not.mp fun hn ↦ hnone ⟨e, he, hn⟩
  have hTT_q₀ :
      IsTwoTerminal (posGraph t) (gadgetIntV addr q₀)
        (gadgetVert addr q₀ 0) (gadgetVert addr q₀ 9) :=
    isTwoTerminal_gadgetIntV addr q₀
  have hcv₀ := chord_verts_in_gadget addr q₀ r₀
  obtain ⟨Q_esc, hQesc⟩ :=
    hTT_q₀.extract_escape (σ C₀) hcv₀.1 hcv₀.2.1 hcv₀.2.2 hex_out₀
  -- `Q_esc` cannot stay inside `blockIntV addr` without crossing `gadgetIntV addr q₀`.
  have hex_blk_out : ∃ e ∈ Q_esc.1.edges, ¬ edgeTouches (blockIntV addr) e := by
    by_contra hall_nb
    have hall_b : ∀ e ∈ Q_esc.1.edges, edgeTouches (blockIntV addr) e :=
      fun e he ↦ Classical.not_not.mp fun hn ↦ hall_nb ⟨e, he, hn⟩
    have hL₀ : gadgetVert addr q₀ 0 ∈ gadgetLeftSet addr q₀ := by
      rw [gadgetVert_zero, gadgetChain_mem_gadgetLeftSet_iff, Fin.val_castSucc]
    have hR₀ : gadgetVert addr q₀ 9 ∉ gadgetLeftSet addr q₀ := by
      rw [gadgetVert_seven, gadgetChain_mem_gadgetLeftSet_iff, Fin.val_succ]; omega
    obtain ⟨ec, hec, htc⟩ := walk_crosses_gadget addr q₀ Q_esc.1 hall_b hL₀ hR₀
    exact (hQesc ec hec).2 htc
  have hTT_blk := isTwoTerminal_blockIntV addr
  -- Extract block-level escape path `Q_blk_esc` of `σ C₀`, locking out external players of `addr`.
  have hC₀_blk_verts :
      (G.src C₀ ∈ blockIntV addr ∨ G.src C₀ = blockEndL addr ∨ G.src C₀ = blockEndR addr) ∧
      (G.dst C₀ ∈ blockIntV addr ∨ G.dst C₀ = blockEndL addr ∨ G.dst C₀ = blockEndR addr) ∧
      (G.src C₀ ∈ blockIntV addr ∨ G.dst C₀ ∈ blockIntV addr) := by
    have hbv := (player_verts_in_block_of_subAddr (isSubAddr_refl addr)).1 q₀
    refine ⟨hbv (chordS r₀), hbv (chordT r₀), ?_⟩
    rcases hcv₀.2.2 with hs | hd
    · exact Or.inl (gadgetIntV_subset_blockIntV addr q₀ hs)
    · exact Or.inr (gadgetIntV_subset_blockIntV addr q₀ hd)
  obtain ⟨e_blk, he_blk_Q, hnot_blk⟩ := hex_blk_out
  obtain ⟨Q_blk_esc, hQblk_esc⟩ :=
    hTT_blk.extract_escape (σ C₀) hC₀_blk_verts.1 hC₀_blk_verts.2.1 hC₀_blk_verts.2.2
      ⟨e_blk, (hQesc e_blk he_blk_Q).1, hnot_blk⟩
  have hno_ext_blk : ∀ p : PosPlayer t,
      (∃ e ∈ (σ p).1.edges, edgeTouches (blockIntV addr) e) →
        IsPlayerInBlock addr p := by
    intro p hex_p
    by_contra hnot_p
    have hs_not : G.src p ∉ blockIntV addr := fun hm ↦
      hnot_p (isPlayerInBlock_of_endpoint_mem (Or.inl hm))
    have hd_not : G.dst p ∉ blockIntV addr := fun hm ↦
      hnot_p (isPlayerInBlock_of_endpoint_mem (Or.inr hm))
    obtain ⟨Q_in, hQin_ed, _⟩ := hTT_blk.extract_crossing (σ p) hs_not hd_not hex_p
    exact nash_disjoint_subpaths_false h0 h1 hNash hTT_blk.ne (blockIntV addr) Q_blk_esc Q_in
      (fun e he ↦ (hQblk_esc e he).1) (fun e he ↦ (hQin_ed e he).1)
      (fun e he ↦ (hQblk_esc e he).2) (fun e he ↦ (hQin_ed e he).2)
  -- `Q_esc` (and hence `σ C₀`) crosses every other gadget `q₁ ≠ q₀` of `addr`.
  have hcross_other_gad : ∀ q₁ : Fin 6, q₁ ≠ q₀ →
      ∃ e ∈ (σ C₀).1.edges, edgeTouches (gadgetIntV addr q₁) e := by
    intro q₁ hne₁
    have hv_ex : ∃ v_out ∈ Q_esc.1.support, v_out ∉ blockIntV addr := by
      induction e_blk using Sym2.ind with
      | _ u₀ v₀ =>
        refine ⟨u₀, Walk.fst_mem_support_of_mem_edges Q_esc.1 he_blk_Q, ?_⟩
        intro hu₀
        exact hnot_blk ((edgeTouches_mk _ u₀ v₀).mpr (Or.inl hu₀))
    obtain ⟨v_out, hv_sup, hv_not⟩ := hv_ex
    let w_pre := Q_esc.1.takeUntil v_out hv_sup
    let w_suf := Q_esc.1.dropUntil v_out hv_sup
    have hw_spec : w_pre.append w_suf = Q_esc.1 := Walk.take_spec Q_esc.1 hv_sup
    have hpre_Q : ∀ e ∈ w_pre.edges, e ∈ Q_esc.1.edges := by
      intro e he; rw [← hw_spec, Walk.edges_append]; exact List.mem_append_left _ he
    have hsuf_Q : ∀ e ∈ w_suf.edges, e ∈ Q_esc.1.edges := by
      intro e he; rw [← hw_spec, Walk.edges_append]; exact List.mem_append_right _ he
    have hne_val : q₁.1 ≠ q₀.1 := fun h ↦ hne₁ (Fin.ext h)
    by_cases hlt : q₁.1 < q₀.1
    · have hstart_in : gadgetVert addr q₀ 0 ∈ blockIntV addr := by
        rw [gadgetVert_zero, gadgetChain_eq_ite]
        have h1 : q₀.castSucc.1 ≠ 0 := by simp only [Fin.val_castSucc]; omega
        have h2 : q₀.castSucc.1 ≠ 6 := by simp only [Fin.val_castSucc]; omega
        simp only [h1, h2, ↓reduceDIte, blockIntV, mem_filter, mem_univ, true_and]
        exact isSubAddr_refl addr
      obtain ⟨b_L, hb_L, q_L, _, hpre_eq, hqL_ed, _⟩ :=
        prefix_exit_of_mem hTT_blk w_pre hstart_in hv_not
      have hqL_in_Q : ∀ e ∈ q_L.edges, e ∈ Q_esc.1.edges := by
        intro e he; apply hpre_Q; rw [hpre_eq, Walk.edges_append]; exact List.mem_append_left _ he
      have hb_eq : b_L = blockEndL addr := by
        rcases hb_L with rfl | rfl
        · rfl
        · exfalso
          have hL0 : gadgetVert addr q₀ 0 ∈ gadgetLeftSet addr q₀ := by
            rw [gadgetVert_zero, gadgetChain_mem_gadgetLeftSet_iff, Fin.val_castSucc]
          have hR0 : blockEndR addr ∉ gadgetLeftSet addr q₀ := by
            rw [← gadgetChain_six, gadgetChain_mem_gadgetLeftSet_iff]
            change ¬ (6 ≤ q₀.1); omega
          obtain ⟨ec, hec, htc⟩ := walk_crosses_gadget addr q₀ q_L hqL_ed hL0 hR0
          exact (hQesc ec (hqL_in_Q ec hec)).2 htc
      subst hb_eq
      have h0_L1 : blockEndL addr ∈ gadgetLeftSet addr q₁ := by
        rw [← gadgetChain_zero, gadgetChain_mem_gadgetLeftSet_iff]
        exact Nat.zero_le _
      have hstart_notL1 : gadgetVert addr q₀ 0 ∉ gadgetLeftSet addr q₁ := by
        rw [gadgetVert_zero, gadgetChain_mem_gadgetLeftSet_iff, Fin.val_castSucc]; omega
      have hrev_ed : ∀ e ∈ q_L.reverse.edges, edgeTouches (blockIntV addr) e := by
        intro e he; rw [Walk.edges_reverse, List.mem_reverse] at he; exact hqL_ed e he
      obtain ⟨ec, hec, htc⟩ := walk_crosses_gadget addr q₁ q_L.reverse hrev_ed h0_L1 hstart_notL1
      rw [Walk.edges_reverse, List.mem_reverse] at hec
      exact ⟨ec, (hQesc ec (hqL_in_Q ec hec)).1, htc⟩
    · have hgt : q₀.1 < q₁.1 := by omega
      have hend_in : gadgetVert addr q₀ 9 ∈ blockIntV addr := by
        rw [gadgetVert_seven, gadgetChain_eq_ite]
        have h1 : q₀.succ.1 ≠ 0 := by simp only [Fin.val_succ]; omega
        have h2 : q₀.succ.1 ≠ 6 := by simp only [Fin.val_succ]; omega
        simp only [h1, h2, ↓reduceDIte, blockIntV, mem_filter, mem_univ, true_and]
        exact isSubAddr_refl addr
      obtain ⟨b_R, hb_R, q_R, _, hsuf_eq, hqR_ed, _⟩ :=
        prefix_exit_of_mem hTT_blk w_suf.reverse hend_in hv_not
      have hqR_in_Q : ∀ e ∈ q_R.edges, e ∈ Q_esc.1.edges := by
        intro e he
        have he_rev : e ∈ w_suf.reverse.edges := by
          rw [hsuf_eq, Walk.edges_append]; exact List.mem_append_left _ he
        rw [Walk.edges_reverse, List.mem_reverse] at he_rev
        exact hsuf_Q e he_rev
      have hb_eq : b_R = blockEndR addr := by
        rcases hb_R with rfl | rfl
        · exfalso
          have hL0 : blockEndL addr ∈ gadgetLeftSet addr q₀ := by
            rw [← gadgetChain_zero, gadgetChain_mem_gadgetLeftSet_iff]
            exact Nat.zero_le _
          have hR0 : gadgetVert addr q₀ 9 ∉ gadgetLeftSet addr q₀ := by
            rw [gadgetVert_seven, gadgetChain_mem_gadgetLeftSet_iff, Fin.val_succ]; omega
          have hrev_ed : ∀ e ∈ q_R.reverse.edges, edgeTouches (blockIntV addr) e := by
            intro e he; rw [Walk.edges_reverse, List.mem_reverse] at he; exact hqR_ed e he
          obtain ⟨ec, hec, htc⟩ := walk_crosses_gadget addr q₀ q_R.reverse hrev_ed hL0 hR0
          rw [Walk.edges_reverse, List.mem_reverse] at hec
          exact (hQesc ec (hqR_in_Q ec hec)).2 htc
        · rfl
      subst hb_eq
      have hend_L1 : gadgetVert addr q₀ 9 ∈ gadgetLeftSet addr q₁ := by
        rw [gadgetVert_seven, gadgetChain_mem_gadgetLeftSet_iff, Fin.val_succ]; omega
      have h6_notL1 : blockEndR addr ∉ gadgetLeftSet addr q₁ := by
        rw [← gadgetChain_six, gadgetChain_mem_gadgetLeftSet_iff]
        change ¬ (6 ≤ q₁.1); omega
      obtain ⟨ec, hec, htc⟩ := walk_crosses_gadget addr q₁ q_R hqR_ed hend_L1 h6_notL1
      exact ⟨ec, (hQesc ec (hqR_in_Q ec hec)).1, htc⟩
  have hC₀_not_in : ∀ q₁ : Fin 6, q₁ ≠ q₀ → ¬ IsPlayerInGadget addr q₁ C₀ := by
    intro q₁ hne₁ hin
    rcases hin with ⟨_, hq_eq⟩ | ⟨_, _, hlt, _⟩
    · exact hne₁ hq_eq.symm
    · omega
  -- Every chord player of every other gadget `q₁ ≠ q₀` is confined to `gadgetIntV addr q₁`!
  have hchord_other : ∀ q₁ : Fin 6, q₁ ≠ q₀ →
      ∀ r₁ : Fin 5, ∀ e ∈ (σ (.chord addr q₁ r₁)).1.edges, edgeTouches (gadgetIntV addr q₁) e := by
    intro q₁ hne₁ r₁
    have hTT_q₁ :
        IsTwoTerminal (posGraph t) (gadgetIntV addr q₁)
          (gadgetVert addr q₁ 0) (gadgetVert addr q₁ 9) :=
      isTwoTerminal_gadgetIntV addr q₁
    have hs₀_not : G.src C₀ ∉ gadgetIntV addr q₁ := fun hm ↦
      hC₀_not_in q₁ hne₁ (isPlayerInGadget_of_endpoint_mem (Or.inl hm))
    have hd₀_not : G.dst C₀ ∉ gadgetIntV addr q₁ := fun hm ↦
      hC₀_not_in q₁ hne₁ (isPlayerInGadget_of_endpoint_mem (Or.inr hm))
    obtain ⟨P₁, hP₁_ed, _⟩ :=
      hTT_q₁.extract_crossing (σ C₀) hs₀_not hd₀_not (hcross_other_gad q₁ hne₁)
    by_contra hnot₁
    have hex_out₁ : ∃ e ∈ (σ (.chord addr q₁ r₁)).1.edges, ¬ edgeTouches (gadgetIntV addr q₁) e := by
      by_contra hnone₁
      exact hnot₁ fun e he ↦ Classical.not_not.mp fun hn ↦ hnone₁ ⟨e, he, hn⟩
    have hcv₁ := chord_verts_in_gadget addr q₁ r₁
    obtain ⟨Q_esc₁, hQesc₁⟩ :=
      hTT_q₁.extract_escape (σ (.chord addr q₁ r₁)) hcv₁.1 hcv₁.2.1 hcv₁.2.2 hex_out₁
    exact nash_disjoint_subpaths_false h0 h1 hNash hTT_q₁.ne (gadgetIntV addr q₁) Q_esc₁ P₁
      (fun e he ↦ (hQesc₁ e he).1) (fun e he ↦ (hP₁_ed e he).1)
      (fun e he ↦ (hQesc₁ e he).2) (fun e he ↦ (hP₁_ed e he).2)
  -- For each of the 5 other gadgets `q₁ ∈ univ.erase q₀`, `gadgetExtPlayers ... q₁` has card `≤ 5`
  -- and `C₀` pays strictly more than `blockScale ε addr / 30` on edges touching `gadgetIntV addr q₁`!
  have hb_pos : 0 < blockScale ε addr := blockScale_pos h0 h1 addr
  have hper_q₁ : ∀ q₁ ∈ (univ : Finset (Fin 6)).erase q₀,
      blockScale ε addr / 30 ≤
        ∑ e ∈ (G.pathEdgeFinset (σ C₀)).filter (edgeTouches (gadgetIntV addr q₁)),
          G.cost e / (G.edgeLoad σ e : ℝ) := by
    intro q₁ hmem₁
    have hne₁ : q₁ ≠ q₀ := ne_of_mem_erase hmem₁
    have hC₀_ext : C₀ ∈ gadgetExtPlayers h0 h1 σ addr q₁ := by
      rw [gadgetExtPlayers, mem_filter]
      exact ⟨mem_univ _, hC₀_not_in q₁ hne₁, hcross_other_gad q₁ hne₁⟩
    have hext_sub :
        gadgetExtPlayers h0 h1 σ addr q₁ ⊆
          (univ : Finset (Fin 5)).image (PosPlayer.chord addr q₀) := by
      intro p hp
      rw [gadgetExtPlayers, mem_filter] at hp
      obtain ⟨_, hnot_in_q₁, ep, hep_ed, hep_tc⟩ := hp
      have hep_blk : edgeTouches (blockIntV addr) ep := by
        rcases hep_tc with ⟨v, hv_q₁, hv_e⟩
        exact ⟨v, gadgetIntV_subset_blockIntV addr q₁ hv_q₁, hv_e⟩
      have hin_blk : IsPlayerInBlock addr p := hno_ext_blk p ⟨ep, hep_ed, hep_blk⟩
      have hedge : ep ∈ (posGraph t).edgeSet := Walk.edges_subset_edgeSet (σ p).1 hep_ed
      cases p with
      | roof => cases hin_blk
      | chord a' q₂ r₂ =>
        rcases (isSubAddr_iff_eq_or_underStep addr a').mp hin_blk with ha' | ⟨⟨q₃, seg₃, sub₃⟩, hu⟩
        · subst a'
          by_cases hq₂_0 : q₂ = q₀
          · subst q₂
            exact mem_image.mpr ⟨r₂, mem_univ r₂, rfl⟩
          · exfalso
            have hq₂_ne₁ : q₂ ≠ q₁ := fun h_eq ↦ hnot_in_q₁ (Or.inl ⟨rfl, h_eq⟩)
            exact edgeTouches_gadgetIntV_disjoint addr hq₂_ne₁ hedge
              (hchord_other q₂ hq₂_0 r₂ ep hep_ed) hep_tc
        · exfalso
          have hq₃_ne₁ : q₃ ≠ q₁ := fun h_eq ↦
            hnot_in_q₁ (Or.inr ⟨seg₃, sub₃, h_eq ▸ hu⟩)
          have hch : addr.1.1 + 1 < t := by
            rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a'.1.2
          have hsub_ch := (isUnderStep_iff_childAddr addr hch (q₃, seg₃, sub₃) a').mp hu
          have hconf := (hchild q₃ seg₃ sub₃ hch).confined (.chord a' q₂ r₂) hsub_ch ep hep_ed
          have hconf_g : edgeTouches (gadgetIntV addr q₃) ep := by
            rcases hconf with ⟨v, hv_c, hv_e⟩
            exact ⟨v, segIntV_subset_gadgetIntV addr q₃ seg₃
              (subCellIntV_subset_segIntV addr q₃ seg₃ sub₃
                (by simpa only [subCellIntV, hch, ↓reduceDIte] using hv_c)), hv_e⟩
          exact edgeTouches_gadgetIntV_disjoint addr hq₃_ne₁ hedge hconf_g hep_tc
      | floor a' q₂ seg₂ sub₂ =>
        exfalso
        rcases (isSubAddr_iff_eq_or_underStep addr a').mp hin_blk with ha' | ⟨⟨q₃, seg₃, sub₃⟩, hu⟩
        · subst a'
          have hq₂_ne₁ : q₂ ≠ q₁ := fun h_eq ↦ hnot_in_q₁ (Or.inl ⟨rfl, h_eq⟩)
          have hconf_s := floor_confined_of_choice (hfloor q₂ seg₂ sub₂) ep hep_ed
          have hconf_g : edgeTouches (gadgetIntV addr q₂) ep := by
            rcases hconf_s with ⟨v, hv_s, hv_e⟩
            exact ⟨v, segIntV_subset_gadgetIntV addr q₂ seg₂ hv_s, hv_e⟩
          exact edgeTouches_gadgetIntV_disjoint addr hq₂_ne₁ hedge hconf_g hep_tc
        · have hq₃_ne₁ : q₃ ≠ q₁ := fun h_eq ↦
            hnot_in_q₁ (Or.inr ⟨seg₃, sub₃, h_eq ▸ hu⟩)
          have hch : addr.1.1 + 1 < t := by
            rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a'.1.2
          have hsub_ch := (isUnderStep_iff_childAddr addr hch (q₃, seg₃, sub₃) a').mp hu
          have hconf := (hchild q₃ seg₃ sub₃ hch).confined (.floor a' q₂ seg₂ sub₂) hsub_ch ep hep_ed
          have hconf_g : edgeTouches (gadgetIntV addr q₃) ep := by
            rcases hconf with ⟨v, hv_c, hv_e⟩
            exact ⟨v, segIntV_subset_gadgetIntV addr q₃ seg₃
              (subCellIntV_subset_segIntV addr q₃ seg₃ sub₃
                (by simpa only [subCellIntV, hch, ↓reduceDIte] using hv_c)), hv_e⟩
          exact edgeTouches_gadgetIntV_disjoint addr hq₃_ne₁ hedge hconf_g hep_tc
    have hext_le4 : (gadgetExtPlayers h0 h1 σ addr q₁).card ≤ 5 := by
      calc (gadgetExtPlayers h0 h1 σ addr q₁).card
          ≤ ((univ : Finset (Fin 5)).image (PosPlayer.chord addr q₀)).card :=
            card_le_card hext_sub
        _ ≤ (univ : Finset (Fin 5)).card := card_image_le
        _ = 5 := by simp
    have hext_pos : 0 < (gadgetExtPlayers h0 h1 σ addr q₁).card :=
      card_pos.mpr ⟨C₀, hC₀_ext⟩
    have hgt₁ :=
      (singleGadget_analysis h0 h1 hNash addr hchild hfloor q₁ (hchord_other q₁ hne₁)).2 C₀ hC₀_ext
    have hdiv_le :
        blockScale ε addr / 30 ≤
          (blockScale ε addr / 6) / ((gadgetExtPlayers h0 h1 σ addr q₁).card : ℝ) := by
      rw [show blockScale ε addr / 30 = (blockScale ε addr / 6) / (5 : ℝ) by ring]
      exact div_le_div_of_nonneg_left (by positivity)
        (Nat.cast_pos.mpr hext_pos) (by exact_mod_cast hext_le4)
    exact hdiv_le.trans hgt₁.le
  have hdisj_gad :
      Set.PairwiseDisjoint (((univ : Finset (Fin 6)).erase q₀) : Set (Fin 6))
        (fun q₁ ↦ (G.pathEdgeFinset (σ C₀)).filter (edgeTouches (gadgetIntV addr q₁))) := by
    intro q₁ _ q₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [mem_filter] at he1 he2
    exact edgeTouches_gadgetIntV_disjoint addr hne
      (Walk.edges_subset_edgeSet (σ C₀).1 ((G.mem_pathEdgeFinset _ _).mp he1.1)) he1.2 he2.2
  have hbi_sub :
      ((univ : Finset (Fin 6)).erase q₀).biUnion
        (fun q₁ ↦ (G.pathEdgeFinset (σ C₀)).filter (edgeTouches (gadgetIntV addr q₁))) ⊆
        G.pathEdgeFinset (σ C₀) := by
    intro e he
    rw [mem_biUnion] at he
    rcases he with ⟨_, _, hf⟩
    exact (mem_filter.mp hf).1
  have hcard5 : ((univ : Finset (Fin 6)).erase q₀).card = 5 := by
    rw [card_erase_of_mem (mem_univ q₀), card_univ, Fintype.card_fin]
  have hpay_ge : (5 : ℝ) * (blockScale ε addr / 30) ≤ G.playerCost σ C₀ := by
    calc (5 : ℝ) * (blockScale ε addr / 30)
        = ∑ _ ∈ (univ : Finset (Fin 6)).erase q₀, (blockScale ε addr / 30) := by
            rw [sum_const, hcard5, nsmul_eq_mul, Nat.cast_ofNat]
      _ ≤ ∑ q₁ ∈ (univ : Finset (Fin 6)).erase q₀,
            ∑ e ∈ (G.pathEdgeFinset (σ C₀)).filter (edgeTouches (gadgetIntV addr q₁)),
              G.cost e / (G.edgeLoad σ e : ℝ) :=
          sum_le_sum hper_q₁
      _ = ∑ e ∈ ((univ : Finset (Fin 6)).erase q₀).biUnion
            (fun q₁ ↦ (G.pathEdgeFinset (σ C₀)).filter (edgeTouches (gadgetIntV addr q₁))),
            G.cost e / (G.edgeLoad σ e : ℝ) :=
          (sum_biUnion hdisj_gad).symm
      _ ≤ G.playerCost σ C₀ :=
          sum_le_sum_of_subset_of_nonneg hbi_sub
            (fun e _ _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _))
  -- Compare with deviating `C₀` to its direct chord edge `directEdge C₀` (`w_{r₀} < α`).
  have hadj_C₀ : G.graph.Adj (G.src C₀) (G.dst C₀) := posGraph_adj_directEdge C₀
  have hdev_le :
      G.playerCost (Function.update σ C₀ (G.singleEdgePath hadj_C₀)) C₀ ≤
        blockScale ε addr * (xParam ε (9 + r₀.1) / (alphaParam ε * 6)) := by
    have hle := G.playerCost_update_singleEdge_le_cost σ C₀ hadj_C₀
    have heq : G.cost s(G.src C₀, G.dst C₀) =
        blockScale ε addr * (xParam ε (9 + r₀.1) / (alphaParam ε * 6)) :=
      posGame_cost_directEdge h0 h1 C₀
    linarith
  have hguard := chord_guard_xParam h0 h1 r₀.2
  have ha_pos : 0 < alphaParam ε := alphaParam_pos h0 h1
  have hcost_lt :
      blockScale ε addr * (xParam ε (9 + r₀.1) / (alphaParam ε * 6)) <
        (5 : ℝ) * (blockScale ε addr / 30) := by
    have hfrac : xParam ε (9 + r₀.1) / (alphaParam ε * 6) < 1 / 6 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hmul := mul_lt_mul_of_pos_left hfrac hb_pos
    linarith
  have hnash_le := hNash C₀ (G.singleEdgePath hadj_C₀)
  linarith

/-- Single inductive step establishing `BlockInvariant h0 h1 σ addr` from child `BlockInvariant`. -/
theorem blockInvariant_step {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    {σ : (posGame t ε h0 h1).Profile} (hNash : (posGame t ε h0 h1).IsPureNash σ)
    (addr : Addr t)
    (hchild : ∀ (q' : Fin 6) (seg' : Fin 9) (sub' : Fin 6) (hch : addr.1.1 + 1 < t),
      BlockInvariant h0 h1 σ (childAddr addr hch (q', seg', sub'))) :
    BlockInvariant h0 h1 σ addr := by
  let G := posGame t ε h0 h1
  have hfloor : ∀ (q : Fin 6) (seg : Fin 9) (sub : Fin 6),
      let F := PosPlayer.floor addr q seg sub
      directEdge F ∈ G.pathEdgeFinset (σ F) ∨
        ∃ hch : addr.1.1 + 1 < t,
          ∀ e ∈ (σ F).1.edges,
            edgeTouches (blockIntV (childAddr addr hch (q, seg, sub))) e :=
    fun q seg sub ↦ floor_choice_step h0 h1 hNash addr hchild q seg sub
  have hchord : ∀ (q : Fin 6) (r : Fin 5),
      ∀ e ∈ (σ (.chord addr q r)).1.edges, edgeTouches (gadgetIntV addr q) e :=
    fun q r ↦ chord_confined_step h0 h1 hNash addr hchild hfloor q r
  -- Every player in `IsPlayerInGadget addr q` keeps all edges touching `gadgetIntV addr q`.
  have hgad_conf : ∀ (q : Fin 6) (p : PosPlayer t), IsPlayerInGadget addr q p →
      ∀ e ∈ (σ p).1.edges, edgeTouches (gadgetIntV addr q) e := by
    intro q p hin e he
    cases p with
    | roof => cases hin
    | chord a' q' r' =>
      rcases hin with ⟨ha', hq'⟩ | ⟨seg', sub', hu⟩
      · subst a'; subst q'; exact hchord q r' e he
      · have hch : addr.1.1 + 1 < t := by
          rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a'.1.2
        have hsub_ch := (isUnderStep_iff_childAddr addr hch (q, seg', sub') a').mp hu
        rcases (hchild q seg' sub' hch).confined (.chord a' q' r') hsub_ch e he with ⟨v, hv_c, hv_e⟩
        exact ⟨v, segIntV_subset_gadgetIntV addr q seg'
          (subCellIntV_subset_segIntV addr q seg' sub'
            (by simpa only [subCellIntV, hch, ↓reduceDIte] using hv_c)), hv_e⟩
    | floor a' q' seg' sub' =>
      rcases hin with ⟨ha', hq'⟩ | ⟨seg'', sub'', hu⟩
      · subst a'; subst q'
        rcases floor_confined_of_choice (hfloor q seg' sub') e he with ⟨v, hv_s, hv_e⟩
        exact ⟨v, segIntV_subset_gadgetIntV addr q seg' hv_s, hv_e⟩
      · have hch : addr.1.1 + 1 < t := by
          rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a'.1.2
        have hsub_ch := (isUnderStep_iff_childAddr addr hch (q, seg'', sub'') a').mp hu
        rcases (hchild q seg'' sub'' hch).confined (.floor a' q' seg' sub') hsub_ch e he with
          ⟨v, hv_c, hv_e⟩
        exact ⟨v, segIntV_subset_gadgetIntV addr q seg''
          (subCellIntV_subset_segIntV addr q seg'' sub''
            (by simpa only [subCellIntV, hch, ↓reduceDIte] using hv_c)), hv_e⟩
  have hblk_gad : ∀ p : PosPlayer t, IsPlayerInBlock addr p →
      ∃ q : Fin 6, IsPlayerInGadget addr q p := by
    intro p hin
    cases p with
    | roof => cases hin
    | chord a' q' _ | floor a' q' _ _ =>
      rcases (isSubAddr_iff_eq_or_underStep addr a').mp hin with ha' | ⟨⟨q₀, seg₀, sub₀⟩, hu⟩
      · subst a'; exact ⟨q', Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨q₀, Or.inr ⟨seg₀, sub₀, hu⟩⟩
  have hconfined : ∀ p : PosPlayer t, IsPlayerInBlock addr p →
      ∀ e ∈ (σ p).1.edges, edgeTouches (blockIntV addr) e := by
    intro p hin e he
    obtain ⟨q, hin_q⟩ := hblk_gad p hin
    rcases hgad_conf q p hin_q e he with ⟨v, hv_q, hv_e⟩
    exact ⟨v, gadgetIntV_subset_blockIntV addr q hv_q, hv_e⟩
  -- Every gadget `q : Fin 6` sees the exact same external player set `extPlayers h0 h1 σ addr`!
  have hgad_ext_eq : ∀ q : Fin 6,
      gadgetExtPlayers h0 h1 σ addr q = extPlayers h0 h1 σ addr := by
    intro q
    ext p
    simp only [gadgetExtPlayers, extPlayers, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hnot_q, ep, hep_ed, hep_tc⟩
      have hep_blk : edgeTouches (blockIntV addr) ep := by
        rcases hep_tc with ⟨v, hv_q, hv_e⟩
        exact ⟨v, gadgetIntV_subset_blockIntV addr q hv_q, hv_e⟩
      refine ⟨?_, ep, hep_ed, hep_blk⟩
      intro hin_b
      obtain ⟨q', hin_q'⟩ := hblk_gad p hin_b
      have hne_q : q' ≠ q := fun h_eq ↦ hnot_q (h_eq ▸ hin_q')
      exact edgeTouches_gadgetIntV_disjoint addr hne_q
        (Walk.edges_subset_edgeSet (σ p).1 hep_ed)
        (hgad_conf q' p hin_q' ep hep_ed) hep_tc
    · rintro ⟨hnot_b, eb, heb_ed, heb_tc⟩
      refine ⟨fun hin_q ↦ hnot_b (isPlayerInBlock_of_isPlayerInGadget hin_q), ?_⟩
      have hs_not : G.src p ∉ blockIntV addr := fun hm ↦
        hnot_b (isPlayerInBlock_of_endpoint_mem (Or.inl hm))
      have hd_not : G.dst p ∉ blockIntV addr := fun hm ↦
        hnot_b (isPlayerInBlock_of_endpoint_mem (Or.inr hm))
      obtain ⟨Q_blk, hQblk_ed, _⟩ :=
        (isTwoTerminal_blockIntV addr).extract_crossing (σ p) hs_not hd_not ⟨eb, heb_ed, heb_tc⟩
      have h0_L : blockEndL addr ∈ gadgetLeftSet addr q := by
        rw [← gadgetChain_zero, gadgetChain_mem_gadgetLeftSet_iff]
        exact Nat.zero_le _
      have h6_notL : blockEndR addr ∉ gadgetLeftSet addr q := by
        rw [← gadgetChain_six, gadgetChain_mem_gadgetLeftSet_iff]
        change ¬ (6 ≤ q.1); omega
      obtain ⟨eg, heg_Q, htg⟩ := walk_crosses_gadget addr q Q_blk.1
        (fun e he ↦ (hQblk_ed e he).2) h0_L h6_notL
      exact ⟨eg, (hQblk_ed eg heg_Q).1, htg⟩
  refine
    { confined := hconfined
      floor_choice := hfloor
      vacuum_chords := ?_
      ext_cost_gt := ?_ }
  · intro hempty q r
    apply (singleGadget_analysis h0 h1 hNash addr hchild hfloor q (hchord q)).1
    rw [hgad_ext_eq q, hempty]
  · intro p hp
    have hper_q : ∀ q ∈ (univ : Finset (Fin 6)),
        (blockScale ε addr / 6) / ((extPlayers h0 h1 σ addr).card : ℝ) <
          ∑ e ∈ (G.pathEdgeFinset (σ p)).filter (edgeTouches (gadgetIntV addr q)),
            G.cost e / (G.edgeLoad σ e : ℝ) := by
      intro q _
      have hp_q : p ∈ gadgetExtPlayers h0 h1 σ addr q := by rwa [hgad_ext_eq q]
      have hgt_q := (singleGadget_analysis h0 h1 hNash addr hchild hfloor q (hchord q)).2 p hp_q
      rwa [hgad_ext_eq q] at hgt_q
    have hdisj_all :
        Set.PairwiseDisjoint ((univ : Finset (Fin 6)) : Set (Fin 6))
          (fun q ↦ (G.pathEdgeFinset (σ p)).filter (edgeTouches (gadgetIntV addr q))) := by
      intro q₁ _ q₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he1 he2
      rw [mem_filter] at he1 he2
      exact edgeTouches_gadgetIntV_disjoint addr hne
        (Walk.edges_subset_edgeSet (σ p).1 ((G.mem_pathEdgeFinset _ _).mp he1.1)) he1.2 he2.2
    have hbi_blk :
        (univ : Finset (Fin 6)).biUnion
          (fun q ↦ (G.pathEdgeFinset (σ p)).filter (edgeTouches (gadgetIntV addr q))) ⊆
          (G.pathEdgeFinset (σ p)).filter (edgeTouches (blockIntV addr)) := by
      intro e he
      rw [mem_biUnion] at he
      rcases he with ⟨q, _, hf⟩
      rw [mem_filter] at hf ⊢
      rcases hf.2 with ⟨v, hv_q, hv_e⟩
      exact ⟨hf.1, v, gadgetIntV_subset_blockIntV addr q hv_q, hv_e⟩
    calc blockScale ε addr / ((extPlayers h0 h1 σ addr).card : ℝ)
        = ∑ _ : Fin 6, (blockScale ε addr / 6) / ((extPlayers h0 h1 σ addr).card : ℝ) := by
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
            ring
      _ < ∑ q : Fin 6,
            ∑ e ∈ (G.pathEdgeFinset (σ p)).filter (edgeTouches (gadgetIntV addr q)),
              G.cost e / (G.edgeLoad σ e : ℝ) :=
          sum_lt_sum_of_nonempty univ_nonempty hper_q
      _ = ∑ e ∈ (univ : Finset (Fin 6)).biUnion
            (fun q ↦ (G.pathEdgeFinset (σ p)).filter (edgeTouches (gadgetIntV addr q))),
            G.cost e / (G.edgeLoad σ e : ℝ) :=
          (sum_biUnion hdisj_all).symm
      _ ≤ ∑ e ∈ (G.pathEdgeFinset (σ p)).filter (edgeTouches (blockIntV addr)),
            G.cost e / (G.edgeLoad σ e : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hbi_blk
            (fun e _ _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _))

/-- **Full Bottom-Up Block Invariant (`Lemma 1`)**:
In any pure Nash equilibrium `σ` of `posGame t ε`, `BlockInvariant h0 h1 σ addr` holds at every
block `addr : Addr t`. -/
theorem blockInvariant_all {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    {σ : (posGame t ε h0 h1).Profile} (hNash : (posGame t ε h0 h1).IsPureNash σ)
    (addr : Addr t) :
    BlockInvariant h0 h1 σ addr := by
  have haux : ∀ (rem : Nat) (a : Addr t), t - 1 - a.1.1 = rem → BlockInvariant h0 h1 σ a := by
    intro rem
    induction rem with
    | zero =>
      intro a hrem
      apply blockInvariant_step h0 h1 hNash a
      intro _ _ _ hch
      exfalso; omega
    | succ rem ih =>
      intro a hrem
      apply blockInvariant_step h0 h1 hNash a
      intro q' seg' sub' hch
      apply ih (childAddr a hch (q', seg', sub'))
      dsimp only [childAddr]
      omega
  exact haux (t - 1 - addr.1.1) addr rfl


/-! # Part 7: every equilibrium plays the direct edges -/


open Finset SimpleGraph

private lemma walk_edges_nonempty_of_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (w : G.Walk u v) :
    ∃ e ∈ w.edges, True := by
  cases w with
  | nil => exact absurd rfl hne
  | @cons _ y _ _ _ => exact ⟨s(u, y), List.mem_cons_self, trivial⟩

/-- In any pure Nash equilibrium of `posGame t ε` (`t ≥ 1`), the roof player uses its direct edge. -/
lemma posGame_roof_direct {t : Nat} (ht : 1 ≤ t) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    {σ : (posGame t ε h0 h1).Profile} (hNash : (posGame t ε h0 h1).IsPureNash σ) :
    directEdge .roof ∈ (posGame t ε h0 h1).pathEdgeFinset (σ .roof) := by
  let G := posGame t ε h0 h1
  let topAddr : Addr t := ⟨⟨0, ht⟩, Fin.elim0⟩
  by_contra hnot_dir
  have hnot_ed : directEdge .roof ∉ (σ .roof).1.edges :=
    fun hm ↦ hnot_dir ((G.mem_pathEdgeFinset _ _).mpr hm)
  have hall_nonroof_in : ∀ p : PosPlayer t, p ≠ .roof → IsPlayerInBlock topAddr p := by
    intro p hp
    cases p with
    | roof => exact absurd rfl hp
    | chord a _ _ | floor a _ _ _ =>
      exact ⟨Nat.zero_le _, fun i ↦ Fin.elim0 i⟩
  obtain ⟨e₀, he₀, _⟩ := walk_edges_nonempty_of_ne (playerSrc_ne_playerDst .roof) (σ .roof).1
  have hedge₀ : e₀ ∈ (posGraph t).edgeSet := Walk.edges_subset_edgeSet (σ .roof).1 he₀
  rw [posGraph, edgeSet_fromEdgeSet] at hedge₀
  rcases hedge₀.1 with ⟨p₀, rfl⟩
  have hp₀_ne : p₀ ≠ .roof := fun h_eq ↦ hnot_ed (h_eq ▸ he₀)
  have het₀ : edgeTouches (blockIntV topAddr) (directEdge p₀) :=
    (directEdge_touches_blockIntV_iff topAddr p₀).mpr (hall_nonroof_in p₀ hp₀_ne)
  have hroof_ext : PosPlayer.roof ∈ extPlayers h0 h1 σ topAddr := by
    rw [extPlayers, mem_filter]
    exact ⟨mem_univ _, (fun h ↦ by cases h), directEdge p₀, he₀, het₀⟩
  have hext_eq : extPlayers h0 h1 σ topAddr = {.roof} := by
    apply Subset.antisymm
    · intro p hp
      rw [extPlayers, mem_filter] at hp
      rw [mem_singleton]
      by_contra hne
      exact hp.2.1 (hall_nonroof_in p hne)
    · rw [singleton_subset_iff]; exact hroof_ext
  have hgt := (blockInvariant_all h0 h1 hNash topAddr).ext_cost_gt .roof hroof_ext
  have hcard1 : (extPlayers h0 h1 σ topAddr).card = 1 := by rw [hext_eq, card_singleton]
  have hscale1 : blockScale ε topAddr = 1 := by
    simp [topAddr, blockScale, blockScaleAux]
  rw [hcard1, hscale1, Nat.cast_one, div_one] at hgt
  have hpay_gt : 1 < G.playerCost σ .roof :=
    hgt.trans_le (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun e _ _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _)))
  have hadj_r : G.graph.Adj (G.src .roof) (G.dst .roof) := posGraph_adj_directEdge .roof
  have hdev_le : G.playerCost (Function.update σ .roof (G.singleEdgePath hadj_r)) .roof ≤ 1 := by
    have hle := G.playerCost_update_singleEdge_le_cost σ .roof hadj_r
    have heq : G.cost s(G.src .roof, G.dst .roof) = 1 := posGame_cost_directEdge h0 h1 .roof
    linarith
  have hnash_r := hNash .roof (G.singleEdgePath hadj_r)
  linarith

private lemma extPlayers_step {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    {σ : (posGame t ε h0 h1).Profile} (hNash : (posGame t ε h0 h1).IsPureNash σ)
    (addr : Addr t) (hempty : extPlayers h0 h1 σ addr = ∅) :
    (∀ (q : Fin 6) (seg : Fin 9) (sub : Fin 6),
      directEdge (.floor addr q seg sub) ∈
        (posGame t ε h0 h1).pathEdgeFinset (σ (.floor addr q seg sub))) ∧
    (∀ (q : Fin 6) (seg : Fin 9) (sub : Fin 6) (hch : addr.1.1 + 1 < t),
      extPlayers h0 h1 σ (childAddr addr hch (q, seg, sub)) = ∅) := by
  let G := posGame t ε h0 h1
  have hinv := blockInvariant_all h0 h1 hNash
  have hchords_dir := (hinv addr).vacuum_chords hempty
  -- Disjointness between distinct sub-cells `(q₁, seg₁, sub₁) ≠ (q, seg, sub)` at `addr`.
  have hsubCell_disj_triple :
      ∀ {q₁ q : Fin 6} {seg₁ seg : Fin 9} {sub₁ sub : Fin 6},
        (q₁, seg₁, sub₁) ≠ (q, seg, sub) →
        ∀ {e : Sym2 (PosVertex t)}, e ∈ (posGraph t).edgeSet →
          edgeTouches (subCellIntV addr q₁ seg₁ sub₁) e →
          ¬ edgeTouches (subCellIntV addr q seg sub) e := by
    intro q₁ q seg₁ seg sub₁ sub hne e hedge h1 h2
    by_cases hq : q₁ = q
    · subst q₁
      by_cases hseg : seg₁ = seg
      · subst seg₁
        have hsub : sub₁ ≠ sub := fun hs ↦ hne (by rw [hs])
        exact edgeTouches_subCellIntV_disjoint addr q seg hsub hedge h1 h2
      · have hs1 : edgeTouches (segIntV addr q seg₁) e := by
          rcases h1 with ⟨v, hv, he⟩; exact ⟨v, subCellIntV_subset_segIntV addr q seg₁ sub₁ hv, he⟩
        have hs2 : edgeTouches (segIntV addr q seg) e := by
          rcases h2 with ⟨v, hv, he⟩; exact ⟨v, subCellIntV_subset_segIntV addr q seg sub hv, he⟩
        exact edgeTouches_segIntV_disjoint addr q hseg hedge hs1 hs2
    · have hg1 : edgeTouches (gadgetIntV addr q₁) e := by
        rcases h1 with ⟨v, hv, he⟩
        exact ⟨v, segIntV_subset_gadgetIntV addr q₁ seg₁
          (subCellIntV_subset_segIntV addr q₁ seg₁ sub₁ hv), he⟩
      have hg2 : edgeTouches (gadgetIntV addr q) e := by
        rcases h2 with ⟨v, hv, he⟩
        exact ⟨v, segIntV_subset_gadgetIntV addr q seg
          (subCellIntV_subset_segIntV addr q seg sub hv), he⟩
      exact edgeTouches_gadgetIntV_disjoint addr hq hedge hg1 hg2
  -- For any child under `(q, seg, sub)`, only `F = .floor addr q seg sub` can cross `child`.
  have hchild_ext_sub :
      ∀ (q : Fin 6) (seg : Fin 9) (sub : Fin 6) (hch : addr.1.1 + 1 < t),
        extPlayers h0 h1 σ (childAddr addr hch (q, seg, sub)) ⊆
          {PosPlayer.floor addr q seg sub} := by
    intro q seg sub hch p hp
    set child := childAddr addr hch (q, seg, sub)
    rw [extPlayers, mem_filter] at hp
    obtain ⟨_, hnot_c, ec, hec_ed, het_c⟩ := hp
    have het_cell : edgeTouches (subCellIntV addr q seg sub) ec := by
      simpa only [subCellIntV, hch, ↓reduceDIte] using het_c
    have het_blk : edgeTouches (blockIntV addr) ec := by
      rcases het_cell with ⟨v, hv, he⟩
      exact ⟨v, gadgetIntV_subset_blockIntV addr q
        (segIntV_subset_gadgetIntV addr q seg
          (subCellIntV_subset_segIntV addr q seg sub hv)), he⟩
    have hin_addr : IsPlayerInBlock addr p := by
      by_contra hnot_a
      have hp_ext : p ∈ extPlayers h0 h1 σ addr :=
        mem_filter.mpr ⟨mem_univ p, hnot_a, ec, hec_ed, het_blk⟩
      rw [hempty] at hp_ext
      exact notMem_empty p hp_ext
    have hedge : ec ∈ (posGraph t).edgeSet := Walk.edges_subset_edgeSet (σ p).1 hec_ed
    rw [mem_singleton]
    cases p with
    | roof => cases hin_addr
    | chord a' q' r' =>
      exfalso
      rcases (isSubAddr_iff_eq_or_underStep addr a').mp hin_addr with ha' | ⟨⟨q₁, seg₁, sub₁⟩, hu⟩
      · subst a'
        have hsing : (σ (.chord addr q' r')).1.edges = [directEdge (.chord addr q' r')] :=
          isPath_edges_eq_singleton_of_mem (σ _)
            ((G.mem_pathEdgeFinset _ _).mp (hchords_dir q' r'))
        rw [hsing, List.mem_singleton] at hec_ed
        subst hec_ed
        rw [directEdge_touches_blockIntV_iff] at het_c
        rcases het_c with ⟨hle, _⟩; dsimp only [child, childAddr] at hle; omega
      · have hsub₁ := (isUnderStep_iff_childAddr addr hch (q₁, seg₁, sub₁) a').mp hu
        by_cases htr : (q₁, seg₁, sub₁) = (q, seg, sub)
        · rw [htr] at hsub₁; exact hnot_c hsub₁
        · have hconf₁ := (hinv (childAddr addr hch (q₁, seg₁, sub₁))).confined
            (.chord a' q' r') hsub₁ ec hec_ed
          have hcell₁ : edgeTouches (subCellIntV addr q₁ seg₁ sub₁) ec := by
            simpa only [subCellIntV, hch, ↓reduceDIte] using hconf₁
          exact hsubCell_disj_triple htr hedge hcell₁ het_cell
    | floor a' q' seg' sub' =>
      rcases (isSubAddr_iff_eq_or_underStep addr a').mp hin_addr with ha' | ⟨⟨q₁, seg₁, sub₁⟩, hu⟩
      · subst a'
        by_cases htr : (q', seg', sub') = (q, seg, sub)
        · injection htr with hq_eq hrest
          injection hrest with hs_eq hsub_eq
          subst q'; subst seg'; subst sub'; rfl
        · exfalso
          rcases (hinv addr).floor_choice q' seg' sub' with hdir' | ⟨_, hch_ed⟩
          · have hsing : (σ (.floor addr q' seg' sub')).1.edges =
                [directEdge (.floor addr q' seg' sub')] :=
              isPath_edges_eq_singleton_of_mem (σ _) ((G.mem_pathEdgeFinset _ _).mp hdir')
            rw [hsing, List.mem_singleton] at hec_ed
            subst hec_ed
            rw [directEdge_touches_blockIntV_iff] at het_c
            rcases het_c with ⟨hle, _⟩; dsimp only [child, childAddr] at hle; omega
          · have hcell' : edgeTouches (subCellIntV addr q' seg' sub') ec := by
              simpa only [subCellIntV, hch, ↓reduceDIte] using hch_ed ec hec_ed
            exact hsubCell_disj_triple htr hedge hcell' het_cell
      · exfalso
        have hsub₁ := (isUnderStep_iff_childAddr addr hch (q₁, seg₁, sub₁) a').mp hu
        by_cases htr : (q₁, seg₁, sub₁) = (q, seg, sub)
        · rw [htr] at hsub₁; exact hnot_c hsub₁
        · have hconf₁ := (hinv (childAddr addr hch (q₁, seg₁, sub₁))).confined
            (.floor a' q' seg' sub') hsub₁ ec hec_ed
          have hcell₁ : edgeTouches (subCellIntV addr q₁ seg₁ sub₁) ec := by
            simpa only [subCellIntV, hch, ↓reduceDIte] using hconf₁
          exact hsubCell_disj_triple htr hedge hcell₁ het_cell
  have hfloor_dir : ∀ (q : Fin 6) (seg : Fin 9) (sub : Fin 6),
      directEdge (.floor addr q seg sub) ∈ G.pathEdgeFinset (σ (.floor addr q seg sub)) := by
    intro q seg sub
    set F := PosPlayer.floor addr q seg sub
    rcases (hinv addr).floor_choice q seg sub with hdir | ⟨hch, hch_ed⟩
    · exact hdir
    · exfalso
      set child := childAddr addr hch (q, seg, sub)
      obtain ⟨e₀, he₀, _⟩ := walk_edges_nonempty_of_ne (playerSrc_ne_playerDst F) (σ F).1
      have hF_ext : F ∈ extPlayers h0 h1 σ child := by
        rw [extPlayers, mem_filter]
        refine ⟨mem_univ _, ?_, e₀, he₀, hch_ed e₀ he₀⟩
        rintro ⟨hle, _⟩; dsimp only [child, childAddr] at hle; omega
      have hext_eq : extPlayers h0 h1 σ child = {F} :=
        Subset.antisymm (hchild_ext_sub q seg sub hch) (singleton_subset_iff.mpr hF_ext)
      have hgt := (hinv child).ext_cost_gt F hF_ext
      have hcard1 : (extPlayers h0 h1 σ child).card = 1 := by rw [hext_eq, card_singleton]
      rw [hcard1, Nat.cast_one, div_one, blockScale_child] at hgt
      have hpay_gt : playerEdgeCost ε F < G.playerCost σ F :=
        hgt.trans_le (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun e _ _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _)))
      have hadj_F : G.graph.Adj (G.src F) (G.dst F) := posGraph_adj_directEdge F
      have hdev_le :
          G.playerCost (Function.update σ F (G.singleEdgePath hadj_F)) F ≤
            playerEdgeCost ε F := by
        have hle := G.playerCost_update_singleEdge_le_cost σ F hadj_F
        have heq : G.cost s(G.src F, G.dst F) = playerEdgeCost ε F :=
          posGame_cost_directEdge h0 h1 F
        linarith
      have hnash_F := hNash F (G.singleEdgePath hadj_F)
      linarith
  refine ⟨hfloor_dir, fun q seg sub hch ↦ ?_⟩
  set F := PosPlayer.floor addr q seg sub
  set child := childAddr addr hch (q, seg, sub)
  rw [eq_empty_iff_forall_notMem]
  intro p hp
  have hp_eq : p = F := mem_singleton.mp (hchild_ext_sub q seg sub hch hp)
  subst p
  rw [extPlayers, mem_filter] at hp
  rcases hp.2.2 with ⟨ec, hec_ed, het_c⟩
  have hsing : (σ F).1.edges = [directEdge F] :=
    isPath_edges_eq_singleton_of_mem (σ F) ((G.mem_pathEdgeFinset _ _).mp (hfloor_dir q seg sub))
  rw [hsing, List.mem_singleton] at hec_ed
  subst hec_ed
  rw [directEdge_touches_blockIntV_iff] at het_c
  rcases het_c with ⟨hle, _⟩; dsimp only [child, childAddr] at hle; omega
/-- **Top-Down Equilibrium Characterization (`Lemma 2`)**:
In any pure Nash equilibrium `σ` of `posGame t ε` (`t ≥ 1`), every player `p` uses its direct edge
`directEdge p`. -/
theorem posGame_nash_all_direct {t : Nat} (ht : 1 ≤ t) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    {σ : (posGame t ε h0 h1).Profile} (hNash : (posGame t ε h0 h1).IsPureNash σ) :
    ∀ p : PosPlayer t, directEdge p ∈ (posGame t ε h0 h1).pathEdgeFinset (σ p) := by
  let G := posGame t ε h0 h1
  have hroof_dir := posGame_roof_direct ht h0 h1 hNash
  have hempty_all : ∀ (d : Nat) (addr : Addr t), addr.1.1 = d →
      extPlayers h0 h1 σ addr = ∅ := by
    intro d
    induction d with
    | zero =>
      intro addr hd0
      rw [eq_empty_iff_forall_notMem]
      intro p hp
      rw [extPlayers, mem_filter] at hp
      rcases hp with ⟨_, hnot_in, ec, hec_ed, het_b⟩
      cases p with
      | roof =>
        have hsing : (σ .roof).1.edges = [directEdge .roof] :=
          isPath_edges_eq_singleton_of_mem (σ .roof)
            ((G.mem_pathEdgeFinset _ _).mp hroof_dir)
        rw [hsing, List.mem_singleton] at hec_ed
        subst hec_ed
        rw [directEdge_touches_blockIntV_iff] at het_b
        cases het_b
      | chord a _ _ | floor a _ _ _ =>
        apply hnot_in
        refine ⟨by omega, fun i ↦ ?_⟩
        exfalso; have := i.2; omega
    | succ d ih =>
      intro addr hds
      rcases addr with ⟨⟨da, hda⟩, fa⟩
      dsimp only at hds
      subst hds
      let pAddr : Addr t := ⟨⟨d, Nat.lt_of_succ_lt hda⟩, Fin.init fa⟩
      have hp_emp := ih pAddr rfl
      rcases hstep : fa (Fin.last d) with ⟨q, seg, sub⟩
      have hchild_eq :
          childAddr pAddr hda (q, seg, sub) = ⟨⟨d + 1, hda⟩, fa⟩ := by
        dsimp only [childAddr, pAddr]
        rw [← hstep, Fin.snoc_init_self]
      rw [← hchild_eq]
      exact (extPlayers_step h0 h1 hNash pAddr hp_emp).2 q seg sub hda
  intro p
  cases p with
  | roof => exact hroof_dir
  | chord addr q r =>
    exact (blockInvariant_all h0 h1 hNash addr).vacuum_chords (hempty_all addr.1.1 addr rfl) q r
  | floor addr q seg sub =>
    exact (extPlayers_step h0 h1 hNash addr (hempty_all addr.1.1 addr rfl)).1 q seg sub

private lemma posGame_socialCost_pos {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (σ : (posGame t ε h0 h1).Profile) :
    0 < (posGame t ε h0 h1).socialCost σ := by
  classical
  let G := posGame t ε h0 h1
  obtain ⟨e₀, he₀, _⟩ := walk_edges_nonempty_of_ne (playerSrc_ne_playerDst .roof) (σ .roof).1
  have he₀_pf : e₀ ∈ G.pathEdgeFinset (σ .roof) := (G.mem_pathEdgeFinset _ _).mpr he₀
  have he₀_es : e₀ ∈ G.graph.edgeSet := Walk.edges_subset_edgeSet (σ .roof).1 he₀
  have he₀_filt : e₀ ∈ G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ e) :=
    mem_filter.mpr ⟨mem_edgeFinset.mpr he₀_es, G.edgeLoad_pos_of_mem he₀_pf⟩
  calc 0 < G.cost e₀ := posGame_cost_pos h0 h1 e₀ he₀_es
    _ ≤ ∑ e ∈ G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ e), G.cost e :=
        single_le_sum (fun e _ ↦ G.cost_nonneg e) he₀_filt

private lemma posGame_optSocialCost_pos {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    0 < (posGame t ε h0 h1).optSocialCost := by
  obtain ⟨σ₀, h₀⟩ := (posGame t ε h0 h1).exists_optSocialCost_eq
  rw [← h₀]
  exact posGame_socialCost_pos h0 h1 σ₀

private lemma geom_inv_sum_telescoping {α : ℝ} (hα : α ≠ 0) (t : Nat) :
    (1 - α) * ∑ d ∈ Finset.range t, (α⁻¹) ^ (d + 1) = (α⁻¹) ^ t - 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hstep : α * (α⁻¹) ^ (t + 1) = (α⁻¹) ^ t := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hα, one_mul]
    linarith

/-- Closed-form lower bound on `(posGame t ε h0 h1).priceOfStability` for every `t ≥ 1` and
`ε ∈ (0, 1]`. -/
theorem posGame_priceOfStability_ge {t : Nat} (ht : 1 ≤ t) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    (alphaParam ε) ^ t +
        (1 + ∑ r ∈ Finset.range 5, xParam ε (9 + r)) *
          ((1 - (alphaParam ε) ^ t) / (1 - alphaParam ε)) ≤
      (posGame t ε h0 h1).priceOfStability := by
  let G := posGame t ε h0 h1
  set α := alphaParam ε
  set W := ∑ r ∈ Finset.range 5, xParam ε (9 + r)
  have hα_pos : 0 < α := alphaParam_pos h0 h1
  have hα_lt1 : α < 1 := alphaParam_lt_one h0.le h1
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have h1mα_pos : 0 < 1 - α := by linarith
  have h1mα_ne : 1 - α ≠ 0 := h1mα_pos.ne'
  have hW_nn : 0 ≤ W := sum_nonneg fun r _ ↦ xParam_nonneg h0.le h1 (9 + r)
  let C_ne : ℝ := 1 + ∑ d ∈ Finset.range t, (1 + W) * (α⁻¹) ^ (d + 1)
  let C_opt : ℝ := (α⁻¹) ^ t
  have hCne_nn : 0 ≤ C_ne := by
    dsimp only [C_ne]
    have hs_nn : 0 ≤ ∑ d ∈ Finset.range t, (1 + W) * (α⁻¹) ^ (d + 1) :=
      sum_nonneg fun d _ ↦ by positivity
    linarith
  have hdiv_le : C_ne / C_opt ≤ G.priceOfStability :=
    G.div_le_priceOfStability
      (posGame_socialCost_pos h0 h1)
      (posGame_exists_opt_le ht h0 h1)
      (fun σ_ne hNash ↦
        (posGame_socialCost_of_all_direct h0 h1 σ_ne
          (posGame_nash_all_direct ht h0 h1 hNash)).symm.le)
      hCne_nn
  have hratio_eq :
      C_ne / C_opt = α ^ t + (1 + W) * ((1 - α ^ t) / (1 - α)) := by
    dsimp only [C_ne, C_opt]
    rw [← Finset.mul_sum]
    have htel := geom_inv_sum_telescoping hα_ne t
    have hsum_eq : ∑ d ∈ Finset.range t, (α⁻¹) ^ (d + 1) = ((α⁻¹) ^ t - 1) / (1 - α) := by
      rw [eq_div_iff h1mα_ne, mul_comm]
      exact htel
    rw [hsum_eq, inv_pow]
    have hpow_ne : α ^ t ≠ 0 := pow_ne_zero t hα_ne
    field_simp [h1mα_ne, hpow_ne]
  rwa [← hratio_eq]


/-! # Part 8: the headline theorems -/

/-- A *proper* instance: every player has two distinct terminals, every edge of the graph has
strictly positive cost, and the social optimum is positive (so that the ratio `priceOfStability`
is meaningful). -/
def IsProperGame {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player]
    [DecidableEq Player] (G : ShapleyNetworkGame V Player) : Prop :=
  (∀ i : Player, G.src i ≠ G.dst i) ∧
  (∀ e ∈ G.graph.edgeSet, 0 < G.cost e) ∧
  0 < G.optSocialCost

theorem posGame_isProper (t : Nat) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    IsProperGame (posGame t ε h0 h1) :=
  ⟨playerSrc_ne_playerDst, posGame_cost_pos h0 h1, posGame_optSocialCost_pos h0 h1⟩

/-- `(1 + Σ chords) / (1 - α)` minus the finite-depth error is a lower bound for the price of
stability of the depth-`t` game. -/
theorem posGame_priceOfStability_ge_closed {t : Nat} (ht : 1 ≤ t) {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε ≤ 1) :
    (alphaParam ε) ^ t +
        (1 + ((1 - ε) * (3675280313 / 4545338014) + ε * (8061 / 10000))) *
          ((1 - (alphaParam ε) ^ t) / (1 - alphaParam ε)) ≤
      (posGame t ε h0 h1).priceOfStability := by
  have h := posGame_priceOfStability_ge ht h0 h1
  rwa [sum_chords_xParam ε] at h

lemma alphaParam_one : alphaParam 1 = 153 / 625 := by
  unfold alphaParam a0Num a1Num; norm_num

/-- Finite depth `t ≥ 1` at the strict interior witness `(x₁, α₁)`, `ε = 1`:
`PoS(G(t,1)) ≥ α₁^t + (1 + W₁)(1 - α₁^t)/(1 - α₁)` with `α₁ = 153/625`, `W₁ = 8061/10000`. -/
theorem priceOfStability_depth {t : Nat} (ht : 1 ≤ t) :
    (153 / 625 : ℝ) ^ t + (1 + 8061 / 10000) * ((1 - (153 / 625 : ℝ) ^ t) / (1 - 153 / 625)) ≤
      (posGame t 1 one_pos le_rfl).priceOfStability := by
  have h := posGame_priceOfStability_ge_closed ht (ε := 1) one_pos le_rfl
  rw [alphaParam_one] at h
  simpa using h

/-- **Depth 3**: `PoS(G(3,1)) ≥ 9,262,256,431 / 3,906,250,000`. -/
theorem priceOfStability_depth_three :
    (9262256431 : ℝ) / 3906250000 ≤ (posGame 3 1 one_pos le_rfl).priceOfStability :=
  le_trans (by norm_num) (priceOfStability_depth (by norm_num))

/-- **Depth 5**: `PoS(G(5,1)) ≥ 3,647,351,899,074,529 / 1,525,878,906,250,000`. -/
theorem priceOfStability_depth_five :
    (3647351899074529 : ℝ) / 1525878906250000 ≤ (posGame 5 1 one_pos le_rfl).priceOfStability :=
  le_trans (by norm_num) (priceOfStability_depth (by norm_num))

/-- The depth-`t` bound tends to `(1 + W(ε))/(1 - α(ε))`. -/
theorem exists_depth_close {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) {B δ : ℝ} (hδ : 0 < δ)
    (hB : B ≤ (1 + ((1 - ε) * (3675280313 / 4545338014) + ε * (8061 / 10000))) /
      (1 - alphaParam ε)) :
    ∃ t : Nat, B - δ ≤ (posGame t ε h0 h1).priceOfStability := by
  set W : ℝ := (1 - ε) * (3675280313 / 4545338014) + ε * (8061 / 10000) with hW
  set α := alphaParam ε with hα
  have hα_pos : 0 < α := alphaParam_pos h0 h1
  have hα_lt1 : α < 1 := alphaParam_lt_one h0.le h1
  have h1mα : 0 < 1 - α := by linarith
  set R : ℝ := (1 + W) / (1 - α) with hR
  have hW0 : 0 ≤ W := by
    have : (0 : ℝ) ≤ 1 - ε := by linarith
    have := h0.le
    positivity
  have hR1 : 1 ≤ R := by
    rw [hR, le_div_iff₀ h1mα]; linarith
  have hR0 : 0 < R - 1 + 1 := by linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < δ / R by
    apply div_pos hδ; linarith) hα_lt1
  refine ⟨n + 1, ?_⟩
  have h := posGame_priceOfStability_ge_closed (t := n + 1) (by omega) h0 h1
  rw [← hW, ← hα] at h
  refine le_trans ?_ h
  have hrew : α ^ (n + 1) + (1 + W) * ((1 - α ^ (n + 1)) / (1 - α)) =
      R - (R - 1) * α ^ (n + 1) := by
    rw [hR]; field_simp [h1mα.ne']; ring
  rw [hrew]
  have hpow : α ^ (n + 1) ≤ α ^ n := pow_le_pow_of_le_one hα_pos.le hα_lt1.le (Nat.le_succ n)
  have hRpos : 0 < R := by linarith
  have h2 : (R - 1) * α ^ (n + 1) ≤ δ := by
    calc (R - 1) * α ^ (n + 1) ≤ R * (δ / R) := by
          apply mul_le_mul (by linarith) (le_trans hpow hn.le) (pow_nonneg hα_pos.le _) hRpos.le
      _ = δ := by field_simp [hRpos.ne']
  linarith

/-- **Strict interior witness, asymptotically**: the depth-`t` games at `ε = 1` have price of
stability arbitrarily close to (at least) `18,061 / 7,552`. -/
theorem interior_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : Nat, (18061 : ℝ) / 7552 - δ ≤ (posGame t 1 one_pos le_rfl).priceOfStability := by
  apply exists_depth_close one_pos le_rfl hδ
  rw [alphaParam_one]; norm_num

/-- **Main theorem** (`sup_G PoS(G) ≥ 8,220,618,327 / 3,430,544,777`): for every `δ > 0` there is a
finite undirected Shapley network design game with distinct terminals, strictly positive edge costs
and positive optimum whose price of stability is at least the bound minus `δ`. -/
theorem sup_priceOfStability_ge {δ : ℝ} (hδ : 0 < δ) :
    ∃ (V Player : Type) (_ : Fintype V) (_ : DecidableEq V)
      (_ : Fintype Player) (_ : DecidableEq Player)
      (G : ShapleyNetworkGame V Player),
      IsProperGame G ∧ (8220618327 : ℝ) / 3430544777 - δ ≤ G.priceOfStability := by
  set ε : ℝ := min 1 (δ / 2) with hεdef
  have h0 : 0 < ε := lt_min one_pos (half_pos hδ)
  have h1 : ε ≤ 1 := min_le_left _ _
  have hε : ε ≤ δ / 2 := min_le_right _ _
  have hB : (8220618327 : ℝ) / 3430544777 - ε ≤
      (1 + ((1 - ε) * (3675280313 / 4545338014) + ε * (8061 / 10000))) /
        (1 - alphaParam ε) := by
    have h1mα : 0 < 1 - alphaParam ε := by
      have := alphaParam_lt_one h0.le h1; linarith
    rw [le_div_iff₀ h1mα]
    unfold alphaParam a0Num a1Num
    push_cast
    nlinarith
  obtain ⟨t, ht⟩ := exists_depth_close h0 h1 (half_pos hδ) hB
  exact ⟨PosVertex t, PosPlayer t, inferInstance, inferInstance, inferInstance, inferInstance,
    posGame t ε h0 h1, posGame_isProper t h0 h1, by linarith⟩

/-- The same statement as a bound on every upper bound of the price of stability: any `B` that
bounds `PoS(G)` over all proper finite games is at least `8,220,618,327 / 3,430,544,777`. -/
theorem le_of_forall_priceOfStability_le {B : ℝ}
    (hB : ∀ (V Player : Type) [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
      (G : ShapleyNetworkGame V Player), IsProperGame G → G.priceOfStability ≤ B) :
    (8220618327 : ℝ) / 3430544777 ≤ B := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨V, P, _, _, _, _, G, hG, h⟩ := sup_priceOfStability_ge hδ
  have := hB V P G hG
  linarith

/-- Comparisons with the constants quoted in the package: the new bound exceeds the constants `348/155`,
`7/3`, `39,745,444/17,025,863` and `9,005,268,423/3,817,609,580` quoted in the package. This is
arithmetic only; it says nothing about which of these is established in the literature. -/
theorem bound_comparisons :
    (348 : ℝ) / 155 < 7 / 3 ∧ (7 : ℝ) / 3 < 39745444 / 17025863 ∧
    (39745444 : ℝ) / 17025863 < 9005268423 / 3817609580 ∧
    (9005268423 : ℝ) / 3817609580 < 9262256431 / 3906250000 ∧
    (9262256431 : ℝ) / 3906250000 < 3647351899074529 / 1525878906250000 ∧
    (3647351899074529 : ℝ) / 1525878906250000 < 18061 / 7552 ∧
    (18061 : ℝ) / 7552 < 8220618327 / 3430544777 := by
  norm_num

/-- **Non-vacuity**: an explicit proper finite game (depth 3) which has a pure Nash equilibrium and
whose price of stability exceeds the four earlier constants quoted in the package. -/
theorem nonvacuity :
    IsProperGame (posGame 3 1 one_pos le_rfl) ∧
    (∃ σ, (posGame 3 1 one_pos le_rfl).IsPureNash σ) ∧
    (9005268423 : ℝ) / 3817609580 < (posGame 3 1 one_pos le_rfl).priceOfStability :=
  ⟨posGame_isProper 3 one_pos le_rfl, (posGame 3 1 one_pos le_rfl).exists_isPureNash,
    lt_of_lt_of_le (by norm_num) priceOfStability_depth_three⟩

theorem card_posPlayer (t : Nat) :
    Fintype.card (PosPlayer t) = 1 + Fintype.card (Addr t) * 354 := by
  rw [← Fintype.card_congr (posPlayerEquiv t)]
  simp [Fintype.card_sum, Fintype.card_prod]

theorem card_posPlayer_three : Fintype.card (PosPlayer 3) = 37276555 := by
  rw [card_posPlayer]
  simp [Fintype.card_sigma, Fin.sum_univ_succ]

theorem card_posPlayer_five : Fintype.card (PosPlayer 5) = 3913143647755 := by
  rw [card_posPlayer]
  simp [Fintype.card_sigma, Fin.sum_univ_succ]

/-- The vertex set, as in `instFintypePosVertex`. -/
theorem card_posVertex (t : Nat) :
    Fintype.card (PosVertex t) = 2 + Fintype.card (Addr t) * 323 := by
  let e : PosVertex t ≃
      (Bool ⊕ (Addr t × (Fin 5 ⊕ (Fin 6 × Fin 8) ⊕ (Fin 6 × Fin 9 × Fin 5)))) :=
    { invFun := fun
        | Sum.inl false => .rootL
        | Sum.inl true => .rootR
        | Sum.inr ⟨a, Sum.inl q⟩ => .joinV a q
        | Sum.inr ⟨a, Sum.inr (Sum.inl ⟨q, m⟩)⟩ => .mainIntV a q m
        | Sum.inr ⟨a, Sum.inr (Sum.inr ⟨q, seg, s⟩)⟩ => .subIntV a q seg s
      toFun := fun
        | .rootL => Sum.inl false
        | .rootR => Sum.inl true
        | .joinV a q => Sum.inr ⟨a, Sum.inl q⟩
        | .mainIntV a q m => Sum.inr ⟨a, Sum.inr (Sum.inl ⟨q, m⟩)⟩
        | .subIntV a q seg s => Sum.inr ⟨a, Sum.inr (Sum.inr ⟨q, seg, s⟩)⟩
      left_inv := by rintro (_ | _ | _ | _ | _) <;> rfl
      right_inv := by rintro ((_ | _) | ⟨a, q | ⟨q, m⟩ | ⟨q, seg, s⟩⟩) <;> rfl }
  rw [Fintype.card_congr e]
  simp [Fintype.card_sum, Fintype.card_prod]

theorem card_posVertex_three : Fintype.card (PosVertex 3) = 34012225 := by
  rw [card_posVertex]
  simp [Fintype.card_sigma, Fin.sum_univ_succ]

theorem card_posVertex_five : Fintype.card (PosVertex 5) = 3570467226625 := by
  rw [card_posVertex]
  simp [Fintype.card_sigma, Fin.sum_univ_succ]

/-! ### Positive integer weights

Scaling all costs by a common positive factor leaves the price of stability unchanged; at `ε = 1`
and finite depth every cost times `(2448 · 36)^t` is a positive integer. -/

section Scaling
variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]

/-- The game with all edge costs multiplied by `k ≥ 0`. -/
def scaleGame (G : ShapleyNetworkGame V Player) (k : ℝ) (hk : 0 ≤ k) :
    ShapleyNetworkGame V Player :=
  { G with cost := fun e ↦ k * G.cost e
           cost_nonneg := fun e ↦ mul_nonneg hk (G.cost_nonneg e) }

variable (G : ShapleyNetworkGame V Player) (k : ℝ)

lemma scaleGame_playerCost (hk : 0 ≤ k) (σ : G.Profile) (i : Player) :
    (scaleGame G k hk).playerCost σ i = k * G.playerCost σ i := by
  unfold ShapleyNetworkGame.playerCost
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ mul_div_assoc _ _ _

lemma scaleGame_socialCost (hk : 0 ≤ k) (σ : G.Profile) :
    (scaleGame G k hk).socialCost σ = k * G.socialCost σ := by
  classical
  unfold ShapleyNetworkGame.socialCost
  rw [Finset.mul_sum]
  rfl

lemma scaleGame_isPureNash (hk : 0 < k) (σ : G.Profile) :
    (scaleGame G k hk.le).IsPureNash σ ↔ G.IsPureNash σ := by
  refine forall_congr' fun i ↦ forall_congr' fun p ↦ ?_
  rw [scaleGame_playerCost]
  erw [scaleGame_playerCost]
  exact mul_le_mul_iff_right₀ hk

lemma sInf_image_mul {ι : Type*} (s : Set ι) (f : ι → ℝ) (hk : 0 ≤ k) :
    sInf ((fun i ↦ k * f i) '' s) = k * sInf (f '' s) := by
  have h : (fun i ↦ k * f i) '' s = k • (f '' s) := by
    rw [← Set.image_smul, Set.image_image]; rfl
  rw [h, Real.sInf_smul_of_nonneg hk, smul_eq_mul]

lemma scaleGame_optSocialCost (hk : 0 ≤ k) :
    (scaleGame G k hk).optSocialCost = k * G.optSocialCost := by
  unfold ShapleyNetworkGame.optSocialCost
  have h1 : Set.range (scaleGame G k hk).socialCost =
      (fun σ : G.Profile ↦ k * G.socialCost σ) '' Set.univ := by
    rw [Set.image_univ]
    exact congrArg Set.range (funext fun σ ↦ scaleGame_socialCost G k hk σ)
  rw [h1, sInf_image_mul k _ _ hk, Set.image_univ]

lemma scaleGame_priceOfStability (hk : 0 < k) :
    (scaleGame G k hk.le).priceOfStability = G.priceOfStability := by
  have hb : (scaleGame G k hk.le).bestNashSocialCost = k * G.bestNashSocialCost := by
    unfold ShapleyNetworkGame.bestNashSocialCost
    rw [← sInf_image_mul k {σ : G.Profile | G.IsPureNash σ} G.socialCost hk.le]
    refine congrArg sInf (Set.image_congr' (s := {σ : G.Profile | G.IsPureNash σ})
      (fun σ ↦ scaleGame_socialCost G k hk.le σ) |>.symm ▸ ?_)
    exact congrArg _ (Set.ext fun σ ↦ scaleGame_isPureNash G k hk σ)
  unfold ShapleyNetworkGame.priceOfStability
  rw [hb, scaleGame_optSocialCost, mul_div_mul_left _ _ hk.ne']

end Scaling

lemma alphaParam_one_mul : alphaParam 1 * 36 = (88128 : ℝ) / 10000 := by
  rw [alphaParam_one]; norm_num

lemma xParam_one (e : Nat) : xParam 1 e = (x1Num.getD e 0 : ℝ) / 10000 := by
  unfold xParam x1Vec; ring

lemma blockScaleAux_one_int (d : Nat) (f : Fin d → BlockStep) :
    ∃ n : ℕ, blockScaleAux 1 d f * 88128 ^ d = n := by
  induction d with
  | zero => exact ⟨1, by simp [blockScaleAux]⟩
  | succ d ih =>
    obtain ⟨n, hn⟩ := ih (Fin.init f)
    refine ⟨n * x1Num.getD (f (Fin.last d)).2.1.1 0, ?_⟩
    have hstep : blockScaleAux 1 (d + 1) f =
        blockScaleAux 1 d (Fin.init f) *
          (xParam 1 (f (Fin.last d)).2.1.1 / (alphaParam 1 * 36)) := rfl
    rw [hstep, xParam_one, alphaParam_one_mul, pow_succ, Nat.cast_mul, ← hn]
    ring

lemma playerEdgeCost_one_int {t : Nat} (p : PosPlayer t) :
    ∃ n : ℕ, (88128 : ℝ) ^ t * playerEdgeCost 1 p = n := by
  have key : ∀ (addr : Addr t) (m : ℕ),
      ∃ n : ℕ, (88128 : ℝ) ^ t * (blockScale 1 addr * ((m : ℝ) / 88128)) = n := by
    intro addr m
    obtain ⟨n, hn⟩ := blockScaleAux_one_int addr.1.1 addr.2
    obtain ⟨j, hj⟩ : ∃ j, t = addr.1.1 + 1 + j := ⟨t - (addr.1.1 + 1), by
      have := addr.1.2; omega⟩
    refine ⟨n * m * 88128 ^ j, ?_⟩
    have hpow : (88128 : ℝ) ^ t = 88128 ^ addr.1.1 * 88128 * 88128 ^ j := by
      rw [← pow_succ, ← pow_add, ← hj]
    rw [hpow]
    unfold blockScale
    push_cast
    rw [← hn]
    ring
  cases p with
  | roof => exact ⟨88128 ^ t, by simp [playerEdgeCost]⟩
  | chord addr q r =>
    obtain ⟨n, hn⟩ := key addr (6 * x1Num.getD (9 + r.1) 0)
    refine ⟨n, ?_⟩
    rw [← hn]
    dsimp only [playerEdgeCost]
    rw [xParam_one, alphaParam_one]
    push_cast
    ring
  | floor addr q seg sub =>
    obtain ⟨n, hn⟩ := key addr (x1Num.getD seg.1 0)
    refine ⟨n, ?_⟩
    rw [← hn]
    dsimp only [playerEdgeCost]
    rw [xParam_one, alphaParam_one_mul]
    ring

/-- At `ε = 1` the depth-`t` game rescaled by `88128^t` has positive integer edge costs and the
same price of stability. -/
theorem exists_integer_cost_game (t : Nat) :
    ∃ G : ShapleyNetworkGame (PosVertex t) (PosPlayer t),
      IsProperGame G ∧ (∀ e ∈ G.graph.edgeSet, ∃ n : ℕ, 0 < n ∧ G.cost e = n) ∧
      G.priceOfStability = (posGame t 1 one_pos le_rfl).priceOfStability := by
  set G₀ := posGame t 1 one_pos le_rfl with hG₀
  have hk : (0 : ℝ) < 88128 ^ t := by positivity
  have hpr := posGame_isProper t (ε := 1) one_pos le_rfl
  have hpos : ∀ e ∈ G₀.graph.edgeSet, 0 < (88128 : ℝ) ^ t * G₀.cost e :=
    fun e he ↦ mul_pos hk (hpr.2.1 e he)
  refine ⟨scaleGame G₀ _ hk.le, ⟨hpr.1, hpos, ?_⟩, fun e he ↦ ?_,
    scaleGame_priceOfStability G₀ _ hk⟩
  · rw [scaleGame_optSocialCost]; exact mul_pos hk hpr.2.2
  · have he' : e ∈ (posGraph t).edgeSet := he
    rw [posGraph, edgeSet_fromEdgeSet] at he'
    obtain ⟨p, rfl⟩ := he'.1
    obtain ⟨n, hn⟩ := playerEdgeCost_one_int p
    have hc : (scaleGame G₀ _ hk.le).cost (directEdge p) = n := by
      change (88128 : ℝ) ^ t * G₀.cost (directEdge p) = n
      rw [hG₀, posGame_cost_directEdge]
      exact hn
    refine ⟨n, ?_, hc⟩
    have := hpos _ he
    change (0 : ℝ) < (scaleGame G₀ _ hk.le).cost (directEdge p) at this
    rw [hc] at this
    exact_mod_cast this

end AnshelevichPoS

open AnshelevichPoS

#print axioms AnshelevichPoS.sup_priceOfStability_ge
#print axioms AnshelevichPoS.le_of_forall_priceOfStability_le
#print axioms AnshelevichPoS.interior_bound
#print axioms AnshelevichPoS.priceOfStability_depth
#print axioms AnshelevichPoS.priceOfStability_depth_three
#print axioms AnshelevichPoS.priceOfStability_depth_five
#print axioms AnshelevichPoS.posGame_nash_all_direct
#print axioms AnshelevichPoS.checkProfile_of_mem
#print axioms AnshelevichPoS.count_profiles
#print axioms AnshelevichPoS.bound_comparisons
#print axioms AnshelevichPoS.nonvacuity
#print axioms AnshelevichPoS.card_posPlayer_three
#print axioms AnshelevichPoS.card_posPlayer_five
#print axioms AnshelevichPoS.exists_integer_cost_game
#print axioms AnshelevichPoS.card_posVertex_three
#print axioms AnshelevichPoS.card_posVertex_five
#print axioms AnshelevichPoS.count_chordPaths
#print axioms AnshelevichPoS.count_extPaths
