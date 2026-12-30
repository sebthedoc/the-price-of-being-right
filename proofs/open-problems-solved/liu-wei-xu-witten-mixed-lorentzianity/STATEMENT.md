# Lean 4 (Mathlib) formalisation: Liu–Wei–Xu Conjecture 1.1 counterexamples

File: `LiuWeiXuFull.lean` (only `import Mathlib`, Lean 4.36.0). It builds with exit 0, without `sorry`,
`admit`, `native_decide` or new axioms. Every `#print axioms` line in the build output lists
`propext, Classical.choice, Quot.sound` only. Status: **Lean in part**. The algebra, the definitions of
"Lorentzian" and of `F`, the invariant count and the recursion are proved; the geometry is assumed.

## Source check (arXiv:2612.38730v1 source, read 30 December 2026)
Eq. (1.1), Conjecture 1.1, the Lorentzian definition (§2.1), `κ_k = π_*ψ^{k+1}`, `κ₀ = 2g−2+n`, the
pairing `η_{ab}=δ_{a+b,r−2}` and the PPZ primary formula agree with `PROOF.md`. **No error was found**
in the specialisation, the `κ₀` scaling or the definition of `F`.

## Headline theorems (verbatim)
```lean
theorem counterexample₁ {Z : Multiset Mark → ℚ} (hZ : Genus0Theory Z) (s : ℕ) (hs : 595 ≤ s) :
    2 ≤ posEig (hessian_isHermitian (F Z a₁ s)) ∧ F Z a₁ s ≠ 0 ∧
      ¬ IsLorentzian 2 (F Z a₁ s)

theorem counterexample₂ {Z : Multiset Mark → ℚ} (hZ : Genus0Theory Z) (s : ℕ) (hs : 714 ≤ s) :
    2 ≤ posEig (hessian_isHermitian (F Z a₂ s)) ∧ F Z a₂ s ≠ 0 ∧
      ¬ IsLorentzian 2 (F Z a₂ s)

theorem conjecture_false₁ {Z : Multiset Mark → ℚ} (hZ : Genus0Theory Z) :
    ¬ ∀ s : ℕ, IsLorentzian 2 (F Z a₁ s) ∨ F Z a₁ s = 0

theorem conjecture_false₂ {Z : Multiset Mark → ℚ} (hZ : Genus0Theory Z) :
    ¬ ∀ s : ℕ, IsLorentzian 2 (F Z a₂ s) ∨ F Z a₂ s = 0
```

## What the hypotheses and objects are (verbatim)
```lean
def DimOK (m : Multiset Mark) : Prop :=
  3 ≤ Multiset.card m ∧ (∀ x ∈ m, x.2 ≤ 4) ∧ 4 ≤ (m.map Prod.snd).sum ∧
    ((m.map Prod.snd).sum - 4) % 6 = 0 ∧
    ((m.map Prod.snd).sum - 4) / 6 + (m.map Prod.fst).sum + 3 = Multiset.card m

def weights (B : Multiset ℕ) : Multiset ℤ :=
  (B.map (fun k => (Multiset.range (k + 1)).map (fun j : ℕ => (k : ℤ) - 2 * (j : ℤ)))).Sections.map
    Multiset.sum

def dimInv (B : Multiset ℕ) : ℕ := (weights B).count 0 - (weights B).count 2

def ppz (A : Multiset ℕ) : ℚ :=
  ((Multiset.card A - 3).factorial : ℚ) / 6 ^ (Multiset.card A - 3)
    * (dimInv (A.map (fun a => 4 - a)) : ℚ)

def trrRHS (Z : Multiset Mark → ℚ) (e a : ℕ) (p q : Mark) (R : Multiset Mark) : ℚ :=
  (R.powerset.map (fun J =>
    ∑ b ∈ range 5, Z ((e, a) ::ₘ (0, b) ::ₘ J) * Z ((0, 4 - b) ::ₘ p ::ₘ q ::ₘ (R - J)))).sum

structure Genus0Theory (Z : Multiset Mark → ℚ) : Prop where
  /-- Unstable, out-of-range and wrong-dimension correlators vanish. -/
  vanishing : ∀ m, ¬ DimOK m → Z m = 0
  /-- PPZ Theorem 2: genus-0 primaries. -/
  primary : ∀ A : Multiset ℕ, DimOK (A.map (fun a => (0, a))) →
    Z (A.map (fun a => (0, a))) = ppz A
  /-- Genus-0 topological recursion, only at the instances listed in `insts`. -/
  trr : ∀ I ∈ insts, Z I.top = trrRHS Z I.e I.a I.p I.q (I.R : Multiset Mark)

def FullTRR (Z : Multiset Mark → ℚ) : Prop :=
  ∀ (e a : ℕ) (p q : Mark) (R : Multiset Mark),
    Z ((e + 1, a) ::ₘ p ::ₘ q ::ₘ R) = trrRHS Z e a p q R

def baseInt (Z : Multiset Mark → ℚ) (m : Multiset Mark) (ks : Multiset ℕ) : ℚ :=
  match ks.sort (· ≤ ·) with
  | [] => Z m
  | [k] => Z ((k + 1, 0) ::ₘ m)
  | [k, l] => Z ((k + 1, 0) ::ₘ (l + 1, 0) ::ₘ m) - Z ((k + l + 1, 0) ::ₘ m)
  | _ => 0

def Iint {n s : ℕ} (Z : Multiset Mark → ℚ) (a e : Fin n → ℕ) (k : Fin s → ℕ) : ℚ :=
  ((n : ℚ) - 2) ^ (univ.filter (fun u => k u = 0)).card *
    baseInt Z (marks a e) ((univ.val.map k).filter (· ≠ 0))

noncomputable def F {n : ℕ} (Z : Multiset Mark → ℚ) (a : Fin n → ℕ) (s : ℕ) :
    MvPolynomial (Fin n ⊕ Fin s) ℚ :=
  ∑ α ∈ (univ : Finset (Fin n ⊕ Fin s)).finsuppAntidiag 2,
    monomial α (Iint Z a (fun i => α (Sum.inl i)) (fun u => α (Sum.inr u))
      / ∏ v, ((α v).factorial : ℚ))

def MConvex (S : Finset (σ →₀ ℕ)) : Prop :=
  ∀ α ∈ S, ∀ γ ∈ S, ∀ i, γ i < α i → ∃ j, α j < γ j ∧
    α - Finsupp.single i 1 + Finsupp.single j 1 ∈ S ∧
    γ + Finsupp.single i 1 - Finsupp.single j 1 ∈ S

noncomputable def hessian (g : MvPolynomial σ ℚ) : Matrix σ σ ℝ :=
  Matrix.of fun i j => ((constantCoeff (pderiv i (pderiv j g)) : ℚ) : ℝ)

noncomputable def posEig {H : Matrix σ σ ℝ} (hH : H.IsHermitian) : ℕ :=
  (univ.filter (fun i => 0 < hH.eigenvalues i)).card

noncomputable def dpow (β : σ →₀ ℕ) (g : MvPolynomial σ ℚ) : MvPolynomial σ ℚ :=
  β.toMultiset.toList.foldr (fun i h => pderiv i h) g

def IsLorentzian (d : ℕ) (f : MvPolynomial σ ℚ) : Prop :=
  f.IsHomogeneous d ∧ (∀ α, 0 ≤ f.coeff α) ∧ MConvex f.support ∧
    ∀ β : σ →₀ ℕ, β.degree = d - 2 → posEig (hessian_isHermitian (dpow β f)) ≤ 1

def marks {n : ℕ} (a e : Fin n → ℕ) : Multiset Mark := univ.val.map (fun i => (e i, a i))

def a₁ : Fin 7 → ℕ := ![2, 2, 2, 2, 2, 2, 4]
def a₂ : Fin 8 → ℕ := ![1, 3, 3, 3, 3, 3, 3, 3]
```

## Supporting theorems (verbatim)
```lean
theorem finrank_invariants {n : ℕ} (b : Fin n → ℕ) :
    Module.finrank ℚ (invariants b) = dimInv (univ.val.map b)

theorem ppz_eq_finrank {n : ℕ} (a : Fin n → ℕ) :
    ppz (univ.val.map a) = ((n - 3).factorial : ℚ) / 6 ^ (n - 3)
      * (Module.finrank ℚ (invariants (fun i => 4 - a i)) : ℚ)

theorem genus0Theory_Zm : Genus0Theory Zm where
  vanishing m h := if_neg h
  primary A h

theorem eq_Zm_of_mem (m : Multiset Mark) (h : m ∈ insts.map Inst.top) : Z m = Zm m

theorem numbers₁ {Z : Multiset Mark → ℚ} (hZ : Genus0Theory Z) :
    (∀ i j, Z (marks a₁ (δ i + δ j)) = P₁ i j) ∧ (∀ i, Kpsi Z a₁ i = q₁ i) ∧
    Kk11 Z a₁ = 235/36 ∧ Kk2 Z a₁ = 25/36

theorem numbers₂ {Z : Multiset Mark → ℚ} (hZ : Genus0Theory Z) :
    (∀ i j, Z (marks a₂ (δ i + δ j)) = P₂ i j) ∧ (∀ i, Kpsi Z a₂ i = q₂ i) ∧
    Kk11 Z a₂ = 85/9 ∧ Kk2 Z a₂ = 25/27

theorem two_le_posEig {H : Matrix σ σ ℝ} (hH : H.IsHermitian) (u v : σ → ℝ)
    (hu : 0 < u ⬝ᵥ H *ᵥ u) (hv : 0 < v ⬝ᵥ H *ᵥ v) (huv : u ⬝ᵥ H *ᵥ v = 0) :
    2 ≤ posEig hH
```

## Mapping to the claim
| Claim | Lean |
|---|---|
| `F_{0,a;s,0}` of eq. (1.1), `r=6`, `n+s` variables, degree 2 | `F Z a s` (`inl i` = xᵢ, `inr u` = y_u) |
| `a=(2,2,2,2,2,2,4)`, all `s ≥ 595`: nonzero, not Lorentzian, ≥2 positive eigenvalues | `counterexample₁` |
| `a=(1,3,…,3)`, all `s ≥ 714`: same | `counterexample₂` |
| Conjecture 1.1 ("Lorentzian or identically zero, for every s") fails at these data | `conjecture_false₁/₂` |
| PPZ primary = `(n−3)!/r^{n−3} · dim(⊗Sym^{r−2−aᵢ}ℂ²)^{SL₂}` | `ppz`, `ppz_eq_finrank` |
| The eight intersection numbers of each case | `numbers₁`, `numbers₂` (from `Genus0Theory`) |
| Hypotheses are satisfiable | `genus0Theory_Zm` |
| `c=2,d=2` and `c=3,d=2` | the `example` on `∑ aᵢ`; `DimOK` |

## Exactly what is assumed or not formalised
1. **No geometry.** `M̄_{g,n}`, Witten's class, ψ and κ classes are not defined. `Z` is an abstract function
   on multisets of markings `(e,a)`, read as `∫_{M̄_{0,n}} W ∏ψᵢ^{eᵢ}`. That the true correlators satisfy
   `Genus0Theory` is assumed from the literature, not proved. It consists of:
   * *vanishing*: unstable, label `>4`, or dimension mismatch (includes `Sₙ`-symmetry through `Multiset`);
   * *primary*: PPZ Theorem 2;
   * *TRR*: the genus-0 topological recursion relation, only at the 37 instances in `insts`
     (one choice of the three distinguished markings per correlator). `Genus0Theory.of_full` shows that TRR
     at every choice (`FullTRR`) implies it.
2. **κ relations are built into the definition `Iint`/`baseInt`**, not derived:
   `∫Wψ^e κ_k = Z(…, τ_{k+1,0})`, `∫Wψ^e κ_kκ_l = Z(…, τ_{k+1,0}, τ_{l+1,0}) − Z(…, τ_{k+l+1,0})`
   (Arbarello–Cornalba pushforward with the unit axiom `π*W = W`), and `κ₀ = n−2` as a scalar.
   `baseInt` is defined for at most two non-zero κ-indices (all that occur in degree 2); it is 0 beyond.
3. The boundary formula for `κ₁` (eq. (6.2) of the paper), used as a cross-check in `PROOF.md`, is **not** formalised.
4. **Consistency is shown only for `Genus0Theory`** (the model `Zm`: a table of the listed values, PPZ for
   primaries). It is not shown that `Zm` satisfies `FullTRR`, and no WDVV consistency statement is proved.
5. Invariants are `sl₂`-invariants over `ℚ` (kernel of `h, e, f`). Their equality with `SL₂(ℂ)`-invariants
   is the standard Lie-group fact and is not formalised.
6. `IsLorentzian` uses the Hessian characterisation (M-convex support and at most one positive eigenvalue for
   each order-(d−2) derivative) that the paper states; its equivalence with other Brändén–Huh definitions is not
   formalised. Only the Hessian clause is needed to refute it here. M-convexity of `F` is neither used nor proved.
   Sanity checks: `0` and `x_k²` satisfy the definition.
7. Not formalised: the positive-`det(G_s)` statement for `s ≤ 594` (resp. `713`), the sharpness of the thresholds
   and the finite scans in `PROOF.md`. No claim is made that `F` is Lorentzian below the thresholds.

## Reproduce
Run `lake env lean LiuWeiXuFull.lean` in a project with Mathlib v4.36.0.
