# anshelevich-shapley-pos in Lean 4: what is proved

File: `Anshelevich.lean` (imports Mathlib only; Lean/Mathlib v4.36.0), namespace `AnshelevichPoS`.
No `sorry`, `admit`, `native_decide` or new axiom. Every theorem listed
below depends only on `propext`, `Classical.choice`, `Quot.sound` (or a subset).

**Status: the package's lower-bound claims are proved in full, including the structural step**
(every pure Nash equilibrium of the constructed game, all simple paths allowed). Nothing is taken as
a hypothesis. No error was found in the bounds. What is not formalised is listed at the end.

## Attribution
The structural argument is not new here: the game-theoretic foundations, two-terminal lemmas,
recursive construction and block induction are adapted from TruthMines
(github.com/tomato414941/truth-mines, commit 1ff5b838c9bf, MIT licence, `LICENSE-truth-mines`), where
the gadget is p = 4, m = 7. Changed here: the gadget (p = 5, m = 9), the finite certificate and the
headline theorems. The MIT notice is in `LICENSE-truth-mines`.

## Definitions

```lean
structure ShapleyNetworkGame (V Player : Type*) [Fintype V] [DecidableEq V]
    [Fintype Player] [DecidableEq Player] where
  graph : SimpleGraph V
  cost : Sym2 V → ℝ
  cost_nonneg : ∀ e, 0 ≤ cost e
  src : Player → V
  dst : Player → V
  reachable : ∀ i, graph.Reachable (src i) (dst i)

abbrev Profile : Type _ := ∀ i : Player, G.graph.Path (G.src i) (G.dst i)

def pathEdgeFinset {u v : V} (p : G.graph.Path u v) : Finset (Sym2 V) :=
  p.1.edges.toFinset

def edgeLoad (σ : G.Profile) (e : Sym2 V) : ℕ :=
  (univ.filter fun i : Player ↦ e ∈ G.pathEdgeFinset (σ i)).card

noncomputable def playerCost (σ : G.Profile) (i : Player) : ℝ :=
  ∑ e ∈ G.pathEdgeFinset (σ i), G.cost e / (G.edgeLoad σ e : ℝ)

noncomputable def socialCost (σ : G.Profile) : ℝ := by
  classical
  exact ∑ e ∈ G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ e), G.cost e
```

Strategies are simple paths. Player `i` pays `∑_{e ∈ path} cost e / (number of players using e)`;
`socialCost` is the total cost of used edges.

```lean
def IsPureNash (σ : G.Profile) : Prop :=
  ∀ (i : Player) (p' : G.graph.Path (G.src i) (G.dst i)),
    G.playerCost σ i ≤ G.playerCost (Function.update σ i p') i

noncomputable def optSocialCost : ℝ :=
  sInf (Set.range G.socialCost)

noncomputable def bestNashSocialCost : ℝ :=
  sInf (G.socialCost '' {σ : G.Profile | G.IsPureNash σ})

noncomputable def priceOfStability : ℝ :=
  G.bestNashSocialCost / G.optSocialCost

def IsProperGame {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player]
    [DecidableEq Player] (G : ShapleyNetworkGame V Player) : Prop :=
  (∀ i : Player, G.src i ≠ G.dst i) ∧
  (∀ e ∈ G.graph.edgeSet, 0 < G.cost e) ∧
  0 < G.optSocialCost
```

The game `posGame t ε` (depth `t`, `0 < ε ≤ 1`, `k = 6`): one player per edge of the graph, whose
terminals are the ends of that edge. Edge costs: roof edge 1; chord `r` of a gadget in a block of
scale `c`: `c · x_(9+r)(ε) / (6 α(ε))`; floor sub-edge of segment `seg`: `c · x_seg(ε) / (36 α(ε))`,
which is also the scale of the block below it. `x(ε) = (1-ε)x₀ + ε x₁`, `α(ε)` likewise, with exactly
the package's vectors `(x₀, α₀)` and `(x₁, α₁)`.

The parameter vectors:

```lean
def x0Num : List Nat :=
  [391520790, 540069408, 639521580, 481208376, 443838400, 458977548, 586432220, 593933800,
   409835892, 630290856, 677219739, 727805448, 844863314, 795100956]

def x1Num : List Nat :=
  [861, 1188, 1404, 1064, 972, 1015, 1285, 1306, 905, 1382, 1485, 1596, 1854, 1744]

noncomputable def x0Vec (e : Nat) : ℝ :=
  (x0Num.getD e 0 : ℝ) / 4545338014

noncomputable def x1Vec (e : Nat) : ℝ :=
  (x1Num.getD e 0 : ℝ) / 10000

noncomputable def xParam (ε : ℝ) (e : Nat) : ℝ :=
  (1 - ε) * x0Vec e + ε * x1Vec e

noncomputable def alphaParam (ε : ℝ) : ℝ :=
  (1 - ε) * ((a0Num : ℝ) / 4545338014) + ε * ((a1Num : ℝ) / 10000)

noncomputable def blockScaleAux (ε : ℝ) : (d : Nat) → (Fin d → BlockStep) → ℝ
  | 0, _ => 1
  | d + 1, f =>
    let (_, seg, _) := f (Fin.last d)
    blockScaleAux ε d (Fin.init f) * (xParam ε seg.1 / (alphaParam ε * 36))

noncomputable def blockScale {t : Nat} (ε : ℝ) (addr : Addr t) : ℝ :=
  blockScaleAux ε addr.1.1 addr.2
```

```lean
abbrev BlockStep : Type := Fin 6 × Fin 9 × Fin 6

abbrev Addr (t : Nat) : Type := Σ d : Fin t, (Fin d.1 → BlockStep)

inductive PosVertex (t : Nat) where
  | rootL : PosVertex t
  | rootR : PosVertex t
  | joinV (addr : Addr t) (q : Fin 5) : PosVertex t
  | mainIntV (addr : Addr t) (q : Fin 6) (m : Fin 8) : PosVertex t
  | subIntV (addr : Addr t) (q : Fin 6) (seg : Fin 9) (s : Fin 5) : PosVertex t
  deriving DecidableEq

inductive PosPlayer (t : Nat) where
  | roof : PosPlayer t
  | chord (addr : Addr t) (q : Fin 6) (r : Fin 5) : PosPlayer t
  | floor (addr : Addr t) (q : Fin 6) (seg : Fin 9) (sub : Fin 6) : PosPlayer t
  deriving DecidableEq

def chordS (r : Fin 5) : Fin 10 := ![0, 1, 2, 4, 6] r

def chordT (r : Fin 5) : Fin 10 := ![3, 5, 7, 8, 9] r

def gadgetChainAt {t : Nat} (addr : Addr t) (bL bR : PosVertex t) (i : Fin 7) : PosVertex t :=
  if h0 : i.1 = 0 then bL
  else if h6 : i.1 = 6 then bR
  else .joinV addr ⟨i.1 - 1, by omega⟩

def gadgetVertAt {t : Nat} (addr : Addr t) (bL bR : PosVertex t) (q : Fin 6) (u : Fin 10) :
    PosVertex t :=
  if h0 : u.1 = 0 then gadgetChainAt addr bL bR q.castSucc
  else if h7 : u.1 = 9 then gadgetChainAt addr bL bR q.succ
  else .mainIntV addr q ⟨u.1 - 1, by omega⟩

def subVertAt {t : Nat} (addr : Addr t) (bL bR : PosVertex t) (q : Fin 6) (seg : Fin 9)
    (s : Fin 7) : PosVertex t :=
  if h0 : s.1 = 0 then gadgetVertAt addr bL bR q seg.castSucc
  else if h6 : s.1 = 6 then gadgetVertAt addr bL bR q seg.succ
  else .subIntV addr q seg ⟨s.1 - 1, by omega⟩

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

def playerSrc {t : Nat} : PosPlayer t → PosVertex t
  | .roof => .rootL
  | .chord addr q r => gadgetVert addr q (chordS r)
  | .floor addr q seg sub => subVert addr q seg sub.castSucc

def playerDst {t : Nat} : PosPlayer t → PosVertex t
  | .roof => .rootR
  | .chord addr q r => gadgetVert addr q (chordT r)
  | .floor addr q seg sub => subVert addr q seg sub.succ

def directEdge {t : Nat} (p : PosPlayer t) : Sym2 (PosVertex t) :=
  s(playerSrc p, playerDst p)

noncomputable def playerEdgeCost {t : Nat} (ε : ℝ) : PosPlayer t → ℝ
  | .roof => 1
  | .chord addr _ r => blockScale ε addr * (xParam ε (9 + r.1) / (alphaParam ε * 6))
  | .floor addr _ seg _ => blockScale ε addr * (xParam ε seg.1 / (alphaParam ε * 36))

def posGraph (t : Nat) : SimpleGraph (PosVertex t) :=
  SimpleGraph.fromEdgeSet (Set.range (directEdge (t := t)))

noncomputable def posGame (t : Nat) (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) :
    ShapleyNetworkGame (PosVertex t) (PosPlayer t) where
  graph := posGraph t
  cost := fun e ↦ ∑ p ∈ univ.filter (fun p : PosPlayer t ↦ directEdge p = e), playerEdgeCost ε p
  cost_nonneg := fun _ ↦ sum_nonneg fun p _ ↦ (playerEdgeCost_pos h0 h1 p).le
  src := playerSrc
  dst := playerDst
  reachable := fun p ↦ (posGraph_adj_directEdge p).reachable
```

## Headline theorems (verbatim)

### sup PoS ≥ 8,220,618,327 / 3,430,544,777
```lean
theorem sup_priceOfStability_ge {δ : ℝ} (hδ : 0 < δ) :
    ∃ (V Player : Type) (_ : Fintype V) (_ : DecidableEq V)
      (_ : Fintype Player) (_ : DecidableEq Player)
      (G : ShapleyNetworkGame V Player),
      IsProperGame G ∧ (8220618327 : ℝ) / 3430544777 - δ ≤ G.priceOfStability

theorem le_of_forall_priceOfStability_le {B : ℝ}
    (hB : ∀ (V Player : Type) [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
      (G : ShapleyNetworkGame V Player), IsProperGame G → G.priceOfStability ≤ B) :
    (8220618327 : ℝ) / 3430544777 ≤ B
```

The bound is stated this way and not with `sSup`, because price of stability over all multi-source
games is unbounded and Lean's real `sSup` of an unbounded set is a junk value.

### Strict interior witness 18,061 / 7,552 (ε = 1)
```lean
theorem interior_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : Nat, (18061 : ℝ) / 7552 - δ ≤ (posGame t 1 one_pos le_rfl).priceOfStability
```

### Finite depth, ε = 1
```lean
theorem priceOfStability_depth {t : Nat} (ht : 1 ≤ t) :
    (153 / 625 : ℝ) ^ t + (1 + 8061 / 10000) * ((1 - (153 / 625 : ℝ) ^ t) / (1 - 153 / 625)) ≤
      (posGame t 1 one_pos le_rfl).priceOfStability

theorem priceOfStability_depth_three :
    (9262256431 : ℝ) / 3906250000 ≤ (posGame 3 1 one_pos le_rfl).priceOfStability

theorem priceOfStability_depth_five :
    (3647351899074529 : ℝ) / 1525878906250000 ≤ (posGame 5 1 one_pos le_rfl).priceOfStability
```

### Every equilibrium uses the direct edges (the structural step)
```lean
theorem posGame_nash_all_direct {t : Nat} (ht : 1 ≤ t) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    {σ : (posGame t ε h0 h1).Profile} (hNash : (posGame t ε h0 h1).IsPureNash σ) :
    ∀ p : PosPlayer t, directEdge p ∈ (posGame t ε h0 h1).pathEdgeFinset (σ p)
```

### Positive integer weights (PROOF.md §3.3)
```lean
theorem exists_integer_cost_game (t : Nat) :
    ∃ G : ShapleyNetworkGame (PosVertex t) (PosPlayer t),
      IsProperGame G ∧ (∀ e ∈ G.graph.edgeSet, ∃ n : ℕ, 0 < n ∧ G.cost e = n) ∧
      G.priceOfStability = (posGame t 1 one_pos le_rfl).priceOfStability
```

### Finite certificate, by kernel evaluation (`decide +kernel`, integers scaled by 2520)
```lean
def checkProfile (prof : List (List Nat)) : Bool :=
  let eprof := prof.map edgesOfVPath
  (eprof == [[9], [10], [11], [12], [13]] || (List.range 5).any (devWitness eprof [] 0)) &&
  ((properExt prof).all fun vex =>
    let ex := edgesOfVPath vex
    ([1, 2].all fun h => extOk eprof ex h || (List.range 5).any (devWitness eprof ex h)) &&
    extOk eprof ex 3)
```

```lean
theorem checkProfile_of_mem {p0 p1 p2 p3 p4 : List Nat}
    (h0 : p0 ∈ chordPaths 0) (h1 : p1 ∈ chordPaths 1) (h2 : p2 ∈ chordPaths 2)
    (h3 : p3 ∈ chordPaths 3) (h4 : p4 ∈ chordPaths 4)
    (hp : ∀ a ∈ [p0, p1, p2, p3, p4], ∀ b ∈ [p0, p1, p2, p3, p4], vpathProper a b = true) :
    checkProfile [p0, p1, p2, p3, p4] = true

theorem count_chordPaths :
    (List.finRange 5).map (fun r => (chordPaths r).length) = [13, 15, 17, 15, 13]

theorem count_extPaths : (genVPaths 0 9).length = 30

theorem count_profiles :
    properProfiles.length = 391 ∧ (properProfiles.map fun p => (properExt p).length).sum = 786
```

`checkProfile` requires: at `h = 0` all chords direct or a chord deviation; at `h = 1, 2` for every
proper external path the external inequality or a chord deviation; at `h = 3` the external inequality.
Every inequality is checked as `≥` at `x₀` and `>` at `x₁` with the same witness. `h ≥ 4` is handled
by monotonicity in `gadget_h_pos_bound`. The guard `y_r < α` is `chord_guard_xParam`.

### Sizes (GATE.md §4) and non-vacuity
```lean
theorem card_posVertex_three : Fintype.card (PosVertex 3) = 34012225

theorem card_posPlayer_three : Fintype.card (PosPlayer 3) = 37276555

theorem card_posVertex_five : Fintype.card (PosVertex 5) = 3570467226625

theorem card_posPlayer_five : Fintype.card (PosPlayer 5) = 3913143647755

theorem nonvacuity :
    IsProperGame (posGame 3 1 one_pos le_rfl) ∧
    (∃ σ, (posGame 3 1 one_pos le_rfl).IsPureNash σ) ∧
    (9005268423 : ℝ) / 3817609580 < (posGame 3 1 one_pos le_rfl).priceOfStability
```

### Arithmetic of the comparisons
```lean
theorem bound_comparisons :
    (348 : ℝ) / 155 < 7 / 3 ∧ (7 : ℝ) / 3 < 39745444 / 17025863 ∧
    (39745444 : ℝ) / 17025863 < 9005268423 / 3817609580 ∧
    (9005268423 : ℝ) / 3817609580 < 9262256431 / 3906250000 ∧
    (9262256431 : ℝ) / 3906250000 < 3647351899074529 / 1525878906250000 ∧
    (3647351899074529 : ℝ) / 1525878906250000 < 18061 / 7552 ∧
    (18061 : ℝ) / 7552 < 8220618327 / 3430544777
```

## Correspondence with the package claims

| Claim | Theorem |
|---|---|
| sup_G PoS(G) ≥ 8,220,618,327/3,430,544,777 | `sup_priceOfStability_ge` |
| 18,061/7,552 at (x₁, α₁), ε = 1, k = 6 | `interior_bound` (as a lower bound in the limit) |
| PoS(G(3,1)) ≥ 9,262,256,431/3,906,250,000 | `priceOfStability_depth_three` |
| PoS(G(5,1)) ≥ 3,647,351,899,074,529/1,525,878,906,250,000 | `priceOfStability_depth_five` |
| 13/15/17/15/13 chord paths, 30 external, 391 profiles, 786 pairs | `count_*` |

## Not formalised or not checked
- Only `≥` is proved for `PoS`: the optimum is bounded above, not computed. All claimed bounds need only `≥`. Nothing is
  claimed about a game at the boundary point `ε = 0`.
- LP optimality of the vector `x₀` (22 tight constraints, Farkas multipliers, rank), the minimum-slack
  values, the exploratory sweep (floating point) and the statements about other gadgets.
- Literature: novelty, and what the cited sources prove. `bound_comparisons` is arithmetic only.
- `certify_34543.py` is not used by the file; the Lean certificate is independent of it.

## Comparison claims
- The stated gains (+0.1511398401, +0.0629677971, +0.0618853067) agree with the fractions.
- 7/3 and 39,745,444/17,025,863 agree with the TruthMines README and Lean statements at commit
  1ff5b838c9bf (read, not rebuilt); 348/155 agrees with how that README attributes it to Bilò et al.
  A fetch of the repository today showed no later change to its Shapley results.
- 9,005,268,423/3,817,609,580 occurs in `bound_comparisons` and `nonvacuity` only as a number. It has no published source or
  certificate and is not a bound from the literature.
- The arXiv / Hexagon sources named in the package were not opened.

The words "package" above refer to the written report (`PROOF.md`). Edited 30 December 2026 after the report was corrected;
the Lean statements are unchanged.
