# list-edge-coloring-gp: flagship result in Lean 4 + Mathlib

File: `ListEdge.lean` (only `import Mathlib`). Build log and `#print axioms`: `BUILD.log`.
No `sorry`, `admit`, `native_decide` or added axioms.

## Coverage

Theorem 1 and Corollary 2 of `PROOF_OMEGA.md` are formalised **in full**, including
`AT(L(G_p))` and online paintability `χ'_P(G_p)`. No error was found in either statement.
The proof of Corollary 2 is **not** the paper's proof at the sign-computation step (see below).

## Theorem 1: statement as compiled (namespace `ListEdge`)

```lean
/-- The `i`-th smallest (`i = 0, 1, ...`) element of `{0, ..., p-1} \ {0, a}`, for `1 ≤ a < p`
(see `keep_strictMono` and `range_keep`). -/
def keep (a i : ℕ) : ℕ := if i + 1 < a then i + 1 else i + 2

/-- `W(a, b)` of `PROOF_OMEGA.md`: a bijection `φ : F_p \ {0,a} → F_p \ {0,b}` is written as
`φ (keep a i) = keep b (σ i)` with `σ` a permutation of the `p - 2` positions, so that `sgn φ`
with respect to the increasing orders is `sign σ`. The sum runs over those `φ` whose differences
`φ u - u` are pairwise distinct mod `p`. -/
def W (p a b : ℕ) : ℤ :=
  ∑ σ : Equiv.Perm (Fin (p - 2)),
    if Function.Injective (fun i : Fin (p - 2) => (keep b (σ i) : ZMod p) - (keep a i : ZMod p))
    then (Equiv.Perm.sign σ : ℤ) else 0

/-- `Ω_p = W(1,1)`. -/
def Omega (p : ℕ) : ℤ := W p 1 1

theorem keep_strictMono (a : ℕ) : StrictMono (keep a)

theorem range_keep {p a : ℕ} (ha : 1 ≤ a) (hap : a < p) :
    Set.range (fun i : Fin (p - 2) => keep a i) = {u | u < p ∧ u ≠ 0 ∧ u ≠ a}

/-- **Theorem 1** of `PROOF_OMEGA.md`. -/
theorem theorem1 (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (∀ b, 2 ≤ b → b ≤ p - 2 → W p 1 b = 0) ∧
    (W p 1 (p - 1) = W p 1 1 ∧ W p 1 1 = Omega p) ∧
    ((Omega p : ZMod p) = (((p - 1) / 2 : ℕ) : ZMod p) ∧ -2 * (Omega p : ZMod p) = 1)
```

| Text | Lean |
|---|---|
| `W(a,b)`: signed count of bijections `F_p∖{0,a} → F_p∖{0,b}` with distinct `φ(u)-u` | `W p a b` |
| `sgn φ` with respect to the increasing orders | `φ (keep a i) = keep b (σ i)` and `sgn φ = sign σ`; `keep_strictMono`, `range_keep`: `keep a` is the increasing enumeration of `F_p∖{0,a}` |
| `Ω_p = W(1,1)` | `Omega p` |
| 1. `W(1,b)=0` over Z, `2 ≤ b ≤ p-2` | first conjunct |
| 2. `W(1,p-1) = W(1,1) = Ω_p` | second conjunct |
| 3. `Ω_p = (p-1)/2`, `-2Ω_p = 1 (mod p)` | third conjunct |
| every odd prime `p` | `[Fact p.Prime]`, `p ≠ 2` |

Checked by `decide`: `Ω_3 = 1`, `Ω_5 = -3`, `Ω_7 = 3`, `W_5(1,2)=0`, `W_5(1,4)=-3`
(these agree with the table in the text).

## Corollary 2: definitions and statement as compiled

In the general definitions `V` is a type with `[Fintype V] [DecidableEq V]` and `H : SimpleGraph V`.

```lean
/-- `G_p = (C_p ⊔ C_p) ∪ (K_{p,p} - M_0)` on `F_p × {0,1}`. -/
def G (p : ℕ) : SimpleGraph (ZMod p × Fin 2) :=
  SimpleGraph.fromRel fun v w => (v.2 = w.2 ∧ w.1 = v.1 + 1) ∨ (v.2 ≠ w.2 ∧ v.1 ≠ w.1)

/-- `D` is an orientation of `H`: exactly one of the two arcs of every edge. -/
def IsOrientation (H : SimpleGraph V) (D : Finset (V × V)) : Prop :=
  (∀ a ∈ D, H.Adj a.1 a.2) ∧ ∀ u v, H.Adj u v → ((u, v) ∈ D ↔ (v, u) ∉ D)

def outdeg (D : Finset (V × V)) (v : V) : ℕ := #{a ∈ D | a.1 = v}

def indeg (D : Finset (V × V)) (v : V) : ℕ := #{a ∈ D | a.2 = v}

/-- A set of arcs is Eulerian if every vertex has equal in- and out-degree. -/
def IsEulerian (A : Finset (V × V)) : Prop := ∀ v, indeg A v = outdeg A v

/-- Number of even Eulerian spanning subdigraphs of `D`. -/
def EE (D : Finset (V × V)) : ℕ := #{A ∈ D.powerset | IsEulerian A ∧ Even #A}

/-- Number of odd Eulerian spanning subdigraphs of `D`. -/
def EO (D : Finset (V × V)) : ℕ := #{A ∈ D.powerset | IsEulerian A ∧ Odd #A}

/-- The Alon–Tarsi number: the least `k` such that some orientation with all outdegrees `< k`
has `EE ≠ EO`. -/
noncomputable def alonTarsiNumber (H : SimpleGraph V) : ℕ :=
  sInf {k | ∃ D, IsOrientation H D ∧ (∀ v, outdeg D v < k) ∧ EE D ≠ EO D}

/-- Schauz's game of Mr. Paint and Mrs. Correct. `S` is the set of uncoloured vertices and `α v`
the number of erasers left at `v`. Whatever nonempty `U ⊆ S` Mr. Paint marks, Mrs. Correct colours
an independent `C ⊆ U` with the colour of this round and spends one eraser at each other marked
vertex. `α + 1` is the list size. -/
inductive Paintable (H : SimpleGraph V) : Finset V → (V → ℕ) → Prop where
  | strategy (S : Finset V) (α : V → ℕ) (C : Finset V → Finset V)
      (legal : ∀ U ⊆ S, U.Nonempty → C U ⊆ U ∧ (∀ u ∈ C U, ∀ v ∈ C U, ¬H.Adj u v) ∧
        ∀ u ∈ U \ C U, 0 < α u)
      (next : ∀ U ⊆ S, U.Nonempty →
        Paintable H (S \ C U) (fun v => if v ∈ U \ C U then α v - 1 else α v)) :
      Paintable H S α

/-- `H` is `k`-paintable (online `k`-choosable). -/
def IsPaintable (H : SimpleGraph V) (k : ℕ) : Prop := 0 < k ∧ Paintable H univ (fun _ => k - 1)

noncomputable def paintNumber (H : SimpleGraph V) : ℕ := sInf {k | IsPaintable H k}

/-- Every assignment of lists of size at least `k` admits a proper colouring from the lists. -/
def ListColorable (H : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, k ≤ #(L v)) → ∃ c : H.Coloring ℕ, ∀ v, c v ∈ L v

noncomputable def listChromaticNumber (H : SimpleGraph V) : ℕ := sInf {k | ListColorable H k}
```

```lean
/-- **Corollary 2** of `PROOF_OMEGA.md`: `G_p` is a `(p+1)`-regular simple graph on `2p` vertices
with `AT(L(G_p)) = χ'_P(G_p) = χ'_l(G_p) = χ'(G_p) = p + 1`. -/
theorem corollary2 (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    Fintype.card (ZMod p × Fin 2) = 2 * p ∧ (G p).IsRegularOfDegree (p + 1) ∧
    alonTarsiNumber (G p).lineGraph = p + 1 ∧
    paintNumber (G p).lineGraph = p + 1 ∧
    listChromaticNumber (G p).lineGraph = p + 1 ∧
    (G p).lineGraph.chromaticNumber = ((p + 1 : ℕ) : ℕ∞)
```

| Text | Lean |
|---|---|
| `G_p = (C_p ⊔ C_p) ∪ (K_{p,p} - M_0)`, simple | `G p : SimpleGraph (ZMod p × Fin 2)` (second coordinate = layer) |
| `(p+1)`-regular on `2p` vertices | first two conjuncts |
| `L(G_p)` | Mathlib `(G p).lineGraph` |
| `AT(L(G_p)) = p+1` | `alonTarsiNumber`: least `k` with an orientation, all outdegrees `< k`, `EE ≠ EO` |
| `χ'_P(G_p) = p+1` | `paintNumber`: Schauz's Mr. Paint and Mrs. Correct game; `k` tokens = `k-1` erasers per vertex |
| `χ'_l(G_p) = p+1` | `listChromaticNumber`; lists are finite sets of naturals |
| `χ'(G_p) = p+1` (so `G_p` is Class 1) | Mathlib `chromaticNumber` |

Non-vacuity: instances at `p = 3` and `p = 5` are compiled at the end of the file.

## How the proof differs from the paper

* Theorem 1: same route (circulant minor, Jacobi for a 2×2 block, cyclic shift, variable
  scaling, translation action, Wilson). Galois theory is not needed: variable scaling alone gives
  `A_{c,-c} = A_{1,-1}`, and `A = N(0) - N(1)` gives integrality. Identity (2) is `minor_identity`
  (summed over ordered pairs).
* Corollary 2: the paper's `S(G_p)` uses Pfaffian (crossing) signs. The Lean proof uses vertex
  signs on proper edge colourings with translation-invariant local labels, and proves

```lean
/-- Edge names: `x ↦ {(x,0),(x+1,0)}`, `x ↦ {(x,1),(x+1,1)}`, `(x,y) ↦ {(x,0),(y,1)}`. -/
abbrev Edge (p : ℕ) := ZMod p ⊕ ZMod p ⊕ Cross p

def ends : Edge p → Sym2 (ZMod p × Fin 2)
  | .inl x => s((x, 0), (x + 1, 0))
  | .inr (.inl x) => s((x, 1), (x + 1, 1))
  | .inr (.inr q) => s((q.1.1, 0), (q.1.2, 1))

/-- Names of the `p+1` neighbours of a vertex: the two cycle directions and the `p-1` nonzero
differences `y - x` of cross edges. -/
abbrev Nb (p : ℕ) := Bool ⊕ {d : ZMod p // d ≠ 0}

def loc : ZMod p × Fin 2 → Nb p → Edge p
  | (x, 0), .inl true => .inl x
  | (x, 0), .inl false => .inl (x - 1)
  | (x, 0), .inr d => .inr (.inr ⟨(x, x + d.1), fun h => d.2 (by linear_combination -h)⟩)
  | (x, 1), .inl true => .inr (.inl x)
  | (x, 1), .inl false => .inr (.inl (x - 1))
  | (x, 1), .inr d => .inr (.inr ⟨(x - d.1, x), fun h => d.2 (by linear_combination -h)⟩)

abbrev Col (p : ℕ) := Option (ZMod p)

/-- A fixed reference bijection. -/
noncomputable def ρ : Nb p ≃ Col p := Fintype.equivOfCardEq card_Nb_Col

def Proper (c : Edge p → Col p) : Prop := ∀ v, Function.Injective fun n => c (loc v n)

noncomputable def lc {c : Edge p → Col p} (hc : Proper c) (v : ZMod p × Fin 2) : Nb p ≃ Col p :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨hc v, card_Nb_Col⟩)

/-- The sign of a proper edge colouring: the product over the vertices of the signs of the local
bijections. -/
noncomputable def sg {c : Edge p → Col p} (hc : Proper c) : ℤˣ :=
  ∏ v, Equiv.Perm.sign ((lc hc v).trans ρ.symm)

def v0 : ZMod p × Fin 2 := (0, 0)

def Normal (c : Edge p → Col p) : Prop := Proper c ∧ ∀ n, c (loc v0 n) = ρ n

abbrev NC (p : ℕ) [Fact p.Prime] := {c : Edge p → Col p // Normal c}

noncomputable def nsg (c : NC p) : ℤ := (sg c.2.1 : ℤ)

/-- **Reduction**: the signed number of normalised proper edge colourings (signed
one-factorisations) of `G_p` is `2 Ω_p` mod `p`. -/
theorem signed_count_mod (hp : p ≠ 2) [Fintype (NC p)] :
    ((∑ c : NC p, nsg c : ℤ) : ZMod p) = 2 * (Omega p : ZMod p)
```

  i.e. the normalised signed count is `+2Ω_p` (mod `p`), where the paper has `S(G_p) = -2Ω_p` in its
  own sign convention. From this, the coefficient of `∏ x_e^p` in the graph polynomial of `L(G_p)`
  is nonzero (quantitative Nullstellensatz, proved in the file by Lagrange interpolation).
* The "Alon–Tarsi and Schauz framework" that the paper cites is **proved** in the file: Eulerian
  expansion of the graph polynomial (`coeff_arcPoly_outdeg`), list colouring from Mathlib's
  Combinatorial Nullstellensatz (`exists_listColoring`), and Schauz's paintability theorem
  (`paintable_of_coeff`; argument after U. Schauz, Electron. J. Combin. 17 (2010) #R13, Thm 2.1).

## Not formalised

* The Pfaffian sign `eps`, `S(G_p)` as defined in `PROOF_REDUCTION.md`, and its Step 6 sign
  computation (`S = T = -2Ω_p (mod p)`). The relation "vertex signs = ± Pfaffian signs" is not
  proved. So an error confined to the paper's Pfaffian sign bookkeeping would not be detected here;
  Corollary 2 as proved in Lean does not depend on it.
* `PROOF_REDUCTION.md` Lemma 3.1 (signed orthomorphisms), §3.3 (hyperplane identity), and the
  literature statements.
* Remarks around Corollary 2: `G_3 ≅ K_{2,2,2}`, `ω(G_p) = 4`, position relative to the `G_D`
  family, non-planarity etc., and all novelty claims.
* The numerical tables beyond the values listed above (e.g. `p = 11, 13, 17`, composite `n`,
  `N(0)`, `N(1)`), and `verify_gp.py`.
