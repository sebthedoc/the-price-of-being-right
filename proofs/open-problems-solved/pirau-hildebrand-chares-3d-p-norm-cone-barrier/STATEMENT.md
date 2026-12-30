# pirau-chares-disproof: Lean 4 formalisation

File: `Pirau.lean` (imports only `Mathlib`; Lean 4.36.0, the Mathlib of the shared toolchain). Namespace `Pirau`.

## Claim

Chares's conjecture is false for every p in (1,inf) except 2: kappa(p) U_p on the 3-dimensional p-norm cone violates D^3F[h,h,h] <= 2 (D^2F[h,h])^(3/2) at interior points.

**Formalised in full.** The headline theorem is `chares_conjecture_false`; the explicit form is `chares_violation`.
No error was found in the claim or in PROOF.md.

## Definitions (verbatim)

```lean
abbrev E3 := ℝ × ℝ × ℝ
def pnorm (p x y : ℝ) : ℝ := (|x| ^ p + |y| ^ p) ^ (1 / p)

def cone (p : ℝ) : Set E3 := {w | pnorm p w.2.1 w.2.2 ≤ w.1}

def pair (z w : E3) : ℝ := z.1 * w.1 + z.2.1 * w.2.1 + z.2.2 * w.2.2

def dualCone (p : ℝ) : Set E3 := {z | ∀ w ∈ cone p, 0 ≤ pair z w}

def dualSlice (p : ℝ) (w : E3) : Set E3 := {z | z ∈ dualCone p ∧ pair z w ≤ 1}

def U (p : ℝ) (w : E3) : ℝ := Real.log (volume (dualSlice p w)).toReal

def int' (p : ℝ) : Set E3 := {w | pnorm p w.2.1 w.2.2 < w.1}

def kappa (p : ℝ) : ℝ := if p ≤ 2 then p / (2 * p - 1) else p / (p + 1)

def SelfConcordantIneq (K : Set E3) (F : E3 → ℝ) : Prop :=
  ∀ w ∈ interior K, ∀ h : E3,
    iteratedFDeriv ℝ 3 F w (fun _ => h) ≤ 2 * (iteratedFDeriv ℝ 2 F w (fun _ => h)) ^ (3/2 : ℝ)

def w0 (s : ℝ) : E3 := ((1+s)/2, (1-s)/2, 0)
def h0 : E3 := (-1/2, 1/2, 0)
```

Auxiliary definitions used in the statements:

```lean
def qe (p : ℝ) : ℝ := p / (p - 1)
def al (p : ℝ) : ℝ := 1 - 1 / p
def mom (φ : ℝ → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  ∫ w in (0:ℝ)..1, φ w * (1 - w) ^ k / (w + s * (1 - w)) ^ (3 + k)
def G (p : ℝ) (s : ℝ) : ℝ := mom (fk p) 0 s
def G1 (p : ℝ) (s : ℝ) : ℝ := -3 * mom (fk p) 1 s
def G2 (p : ℝ) (s : ℝ) : ℝ := 12 * mom (fk p) 2 s
def G3 (p : ℝ) (s : ℝ) : ℝ := -60 * mom (fk p) 3 s
def L2 (p s : ℝ) : ℝ := (G2 p s * G p s - G1 p s ^ 2) / G p s ^ 2
def L3 (p s : ℝ) : ℝ :=
  (G3 p s * G p s ^ 2 - 3 * G2 p s * G1 p s * G p s + 2 * G1 p s ^ 3) / G p s ^ 3
def ball (q : ℝ) : Set (ℝ × ℝ) := {u | |u.1| ^ q + |u.2| ^ q ≤ 1}
def V (p : ℝ) (w : E3) : ℝ :=
  ∫ u in ball (qe p), ((w.1 + u.1 * w.2.1 + u.2 * w.2.2) ^ 3)⁻¹
def fk (p w : ℝ) : ℝ := (1 - |2 * w - 1| ^ qe p) ^ al p
def gk (p w : ℝ) : ℝ := (2 * qe p) ^ al p * w ^ al p * (1 - w) ^ (1 - al p)
def dk (p w : ℝ) : ℝ := fk p w - gk p w
```

## Headline statements (verbatim)

```lean
theorem chares_conjecture_false (p : ℝ) (hp : 1 < p) (h2 : p ≠ 2) :
    ¬ SelfConcordantIneq (cone p) (fun w => kappa p * U p w)

theorem chares_violation (p : ℝ) (hp : 1 < p) (h2 : p ≠ 2) :
    ∃ s : ℝ, 0 < s ∧ w0 s ∈ interior (cone p) ∧
      0 < iteratedFDeriv ℝ 2 (fun w => kappa p * U p w) (w0 s) (fun _ => h0) ∧
      2 * (iteratedFDeriv ℝ 2 (fun w => kappa p * U p w) (w0 s) (fun _ => h0)) ^ (3/2 : ℝ)
        < iteratedFDeriv ℝ 3 (fun w => kappa p * U p w) (w0 s) (fun _ => h0)

theorem interior_cone {p : ℝ} (hp : 0 < p) : interior (cone p) = int' p

theorem dualCone_eq {p : ℝ} (hp : 1 < p) : dualCone p = cone (qe p)

theorem volume_slice {p : ℝ} (hp : 1 < p) {w : E3} (hw : w ∈ int' p) :
    volume (dualSlice p w) = ENNReal.ofReal (V p w / 3)

theorem contDiffOn_U {p : ℝ} (hp : 1 < p) : ContDiffOn ℝ 3 (U p) (int' p)

theorem U_homogeneous {p : ℝ} (hp : 1 < p) {w : E3} (hw : w ∈ int' p) {l : ℝ} (hl : 0 < l) :
    U p (l • w) = U p w - 3 * Real.log l

theorem core {p : ℝ} (hp : 1 < p) (h2 : p ≠ 2) :
    ∃ s : ℝ, 0 < s ∧ 0 < L2 p s ∧ L3 p s < 0 ∧ 4 * kappa p * L2 p s ^ 3 < L3 p s ^ 2

theorem violation_small {p : ℝ} (hp2 : 2 < p) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < L2 p s ∧ L3 p s < 0 ∧ 4 * kappa p * L2 p s ^ 3 < L3 p s ^ 2

theorem violation_large {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    ∀ᶠ S in atTop, 0 < L2 p S ∧ L3 p S < 0 ∧ 4 * kappa p * L2 p S ^ 3 < L3 p S ^ 2

theorem dk_pos (hp2 : p < 2) {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) : 0 < dk p w

theorem dk_neg (hp2 : 2 < p) {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) : dk p w < 0
```
In `dk_pos`, `dk_neg`, `violation_large`, the hypothesis `hp : 1 < p` is a section variable.

## Mapping to the claim

| Claim / PROOF.md | Lean |
|---|---|
| Cone P_{p,2} | `cone p`; its interior is `{‖x‖_p < t}` (`interior_cone`) |
| U_p = log vol of the dual-cone slice | `U p`, over `dualCone p`, defined as the dual cone; `dualCone_eq` proves it is P_{q,2} |
| kappa(p) U_p | `fun w => kappa p * U p w` |
| D^kF(w)[h,...,h] | `iteratedFDeriv ℝ k F w (fun _ => h)`; U_p is C^3 on the interior (`contDiffOn_U`), so these are genuine derivatives |
| Inequality fails at interior points | `chares_violation`, `chares_conjecture_false` |
| Step 1 (Fubini, 1D integral) | `volume_slice` (all interior w), `V_slice`, `U_line`, `line_derivs` |
| Step 2 (comparison kernel) | `mom_gk` (exact power law), `gk`, `dk` |
| Step 3 (sign of Delta_q) | `dk_pos` (1<p<2), `dk_neg` (p>2) |
| Step 4 (dominated convergence) | `dk_bound` (Delta_q = O(w^(alpha+2))), `tendsto_small`, and the limits inside `violation_large` |
| Step 5 (violation) | `violation_small` (s -> 0+), `violation_large` (S -> inf), `core` |
| Log-homogeneity of degree 3 | `U_homogeneous` |

The witness is w = ((1+s)/2, (1-s)/2, 0), h = (-1/2, 1/2, 0), with s > 0 obtained from the limit (not an explicit number).

## Where the Lean proof differs from PROOF.md (same conclusions)

- A_p is defined as the value of the comparison integral at s = 1; the power law A_p s^(alpha-2) is proved by a Moebius substitution. A_p > 0 is proved.
- For 1 < p < 2 the large-S limit is taken along the same line (a = 1, b = S) as for p > 2, using the w -> 1-w symmetry of f_q.
- Step 5 is proved as an eventual strict inequality from the leading terms, not as a stated o() expansion.

## Not formalised

- The interval-arithmetic certificate at p = 3/2, w = (5,4,0), h = (1,1,0) (verify_chares.py), and the numerical values in PROOF.md section 3 and GATE.md. Hence no explicit numerical counterexample point is proved in Lean; existence is proved for every p != 2.
- The closed form A_p = (2q)^alpha B(alpha+1, 2-alpha).
- The explicit expansions R = (1/a)(1 - (a^2-1) eps s^a + o(s^a)) and its p < 2 counterpart.
- p = 2 (R = 2/3 there); it is not part of the claim.
- Theorem 2 of Pirau–Hildebrand (the lower bound nu >= b_p) and the barrier blow-up property at the boundary; neither is needed to refute the conjecture.
- That the source paper states the conjecture as transcribed: checked by GATE.md, not by Lean.
