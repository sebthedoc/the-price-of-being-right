# puccetti-wang-cm: what the Lean file proves

File: `PuccettiWang.lean` (imports only `Mathlib`), namespace `PuccettiWang`.

## Scope of the comparison with the interval bound

An earlier text claimed that the `Phi` family is strictly stronger than the elementary interval-duality bound
`P(A) - P(B) <= 1/3` for any law. That claim was false and has been withdrawn. The counterexample is checked in Lean
(`phi_family_does_not_imply_interval_bound`, a two-atom law). The sentence at the end of Section 3 of PROOF.md concerned
the uniform-plus-box family, is not refuted by the counterexample and is not proved; it has been replaced by a statement
about the tabulated cases. The Section 5 table of the main repository printed a step bound at w = 0.15, m = 0.60 where
the intervals overlap; it now reads "(overlaps)".

**The mean half is true** (the family implies the mean condition; `F_1` shows strictness):

```lean
theorem mean_bound_implied_lower {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hi : Integrable (fun x => x) ν) {μ α : ℝ} (hμ : ∫ x, x ∂ν = μ) (hα : ∀ᵐ x ∂ν, α ≤ x)
    (hv : 0 < ν (Ioi (3 * μ - 2 * α))) :
    ∃ a b L, 0 < a ∧ a ≤ b ∧ 0 < L ∧ ∫ x, Phi a b L (μ - x) ∂ν < 0

theorem mean_bound_implied_upper {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hi : Integrable (fun x => x) ν) {μ β : ℝ} (hμ : ∫ x, x ∂ν = μ) (hβ : ∀ᵐ x ∂ν, x ≤ β)
    (hv : 0 < ν (Iio (3 * μ - 2 * β))) :
    ∃ a b L, 0 < a ∧ a ≤ b ∧ 0 < L ∧ ∫ x, Phi a b L (x - μ) ∂ν < 0
```

## Definitions

`CM3` is complete mixability for n = 3; `cm3_iff_randomVariables` shows it is the usual random-variable definition.
`densLaw f` is the law with Lebesgue density `f`; `unif a b` is `U([a,b])`.

```lean
noncomputable def Phi (a b L v : ℝ) : ℝ :=
  if v ≤ -2 * b - L then -1
  else if v < -2 * b then 2 + (3 / L) * (v + 2 * b)
  else if v ≤ -2 * a then 2
  else if v < a then -v / a
  else if v ≤ b then -1
  else if v < b + L then -1 + (3 / L) * (v - b)
  else 2

def CM3At (ν : Measure ℝ) (c : ℝ) : Prop :=
  ∃ π : Measure (ℝ × ℝ × ℝ), IsProbabilityMeasure π ∧
    π.map (fun x => x.1) = ν ∧ π.map (fun x => x.2.1) = ν ∧ π.map (fun x => x.2.2) = ν ∧
    ∀ᵐ x ∂π, x.1 + x.2.1 + x.2.2 = c

def CM3 (ν : Measure ℝ) : Prop := ∃ c, CM3At ν c

noncomputable def densLaw (f : ℝ → ℝ) : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (f x)

noncomputable def unif (a b : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Icc a b)

noncomputable def Fpm (p m : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • unif 0 1 + ENNReal.ofReal p • Measure.dirac m

noncomputable def Fbox (p s t : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • unif 0 1 + ENNReal.ofReal p • unif s t

def IsUnimodal (f : ℝ → ℝ) : Prop := ∃ m, MonotoneOn f (Iic m) ∧ AntitoneOn f (Ici m)

def IsBoundedUnimodalDensity (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∃ C, ∀ x, f x ≤ C) ∧ (∫ x, f x) = 1 ∧ IsUnimodal f

noncomputable def box (l r c : ℝ) : ℝ → ℝ := (Icc l r).indicator fun _ => c

noncomputable def tri (m h x : ℝ) : ℝ := max (1 - |x - m| / h) 0 / h

noncomputable def F1 (x : ℝ) : ℝ := box 0 1 (1/2) x + box (13/20) (3/4) 5 x
noncomputable def F2 (x : ℝ) : ℝ := box 0 1 (3/5) x + box (13/20) (3/4) 4 x
noncomputable def f3 (x : ℝ) : ℝ := box 0 1 (1/2) x + (1/2) * tri (7/10) (1/10) x

noncomputable def Dgap (ν : Measure ℝ) (μ t : ℝ) : ℝ :=
  (∫ x, max (3 * μ - 2 * x - t) 0 ∂ν) - ∫ x, max (x - t) 0 ∂ν
```

```lean
theorem cm3_iff_randomVariables (ν : Measure ℝ) :
    CM3 ν ↔ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X1 X2 X3 : Ω → ℝ) (c : ℝ),
      IsProbabilityMeasure P ∧ Measurable X1 ∧ Measurable X2 ∧ Measurable X3 ∧
      P.map X1 = ν ∧ P.map X2 = ν ∧ P.map X3 = ν ∧ ∀ᵐ ω ∂P, X1 ω + X2 ω + X3 ω = c

lemma F1_eq (x : ℝ) : F1 x = (1/2) * box 0 1 1 x + (1/2) * box (13/20) (3/4) (1 / (3/4 - 13/20)) x

lemma F2_eq (x : ℝ) : F2 x = (3/5) * box 0 1 1 x + (2/5) * box (13/20) (3/4) (1 / (3/4 - 13/20)) x
```

## The one cited result, used as an explicit hypothesis (not proved, not an axiom)

Wang and Wang (2011), Theorem 3.5(a) of arXiv:1512.03232, in the case used. The statement is taken as the package
cites it; the original papers were not re-read.

```lean
def WangWang3 : Prop :=
  ∀ g : ℝ → ℝ, Measurable g → (∀ x, 0 ≤ g x) → (∀ x, x ∉ Icc (0:ℝ) 1 → g x = 0) →
    MonotoneOn g (Icc 0 1) → (∫ x, g x) = 1 →
    1/3 ≤ (∫ x, x * g x) → (∫ x, x * g x) ≤ 2/3 → CM3 (densLaw g)
```

It is used only in `theorem2` / `theorem2_sufficiency` (when `0 <= p < 1/3` and `m != 1/2`) and in `proposition3`.
The other citation, Rueschendorf and Uckelmann (2002), is **not needed**: the only case used is `U([0,1])`, whose
3-CM coupling is constructed (`cm3At_unif01`).

## 1. Lemma 1 and Corollary 1

```lean
theorem lemma1 {v1 v2 v3 : ℝ} (hs : v1 + v2 + v3 = 0) :
    0 ≤ Phi a b L v1 + Phi a b L v2 + Phi a b L v3

lemma continuous_Phi : Continuous (Phi a b L)

lemma neg_one_le_Phi (v : ℝ) : -1 ≤ Phi a b L v

lemma Phi_le_two (v : ℝ) : Phi a b L v ≤ 2

theorem corollary1 {ν : Measure ℝ} (h : CM3 ν) (hi : Integrable (fun x => x) ν)
    {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b) (hL : 0 < L) :
    0 ≤ ∫ x, Phi a b L (x - ∫ y, y ∂ν) ∂ν ∧ 0 ≤ ∫ x, Phi a b L ((∫ y, y ∂ν) - x) ∂ν

theorem corollary1_randomVariable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) (hi : Integrable X P)
    (h : CM3 (P.map X)) {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b) (hL : 0 < L) :
    0 ≤ ∫ ω, Phi a b L (X ω - ∫ ω, X ω ∂P) ∂P ∧
      0 ≤ ∫ ω, Phi a b L ((∫ ω, X ω ∂P) - X ω) ∂P

theorem interval_bound {ν : Measure ℝ} {c s t : ℝ} (h : CM3At ν c)
    (hd : Disjoint (Icc s t) (Icc (c - 2 * t) (c - 2 * s))) :
    ν.real (Icc s t) - ν.real (Icc (c - 2 * t) (c - 2 * s)) ≤ 1 / 3

theorem step_bound {p s t mu : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hst : s < t) (hs : 0 ≤ s)
    (ht : t ≤ 1) (hmu : mu = (1 - p) / 2 + p * (s + t) / 2) (hb0 : 0 ≤ 3 * mu - 2 * t)
    (hb1 : 3 * mu - 2 * s ≤ 1) (hd : Disjoint (Icc s t) (Icc (3 * mu - 2 * t) (3 * mu - 2 * s)))
    (h : CM3 (Fbox p s t)) : p ≤ (1/3 + (t - s)) / (1 + (t - s))
```

## 2. F_1, F_2, f_3: bounded unimodal densities, mean condition, not 3-CM

```lean
theorem F1_unimodalDensity : IsBoundedUnimodalDensity F1

theorem F2_unimodalDensity : IsBoundedUnimodalDensity F2

theorem f3_unimodalDensity : IsBoundedUnimodalDensity f3

theorem f3_pos_continuous : (∀ x ∈ Icc (0:ℝ) 1, 0 < f3 x) ∧ ContinuousOn f3 (Icc 0 1)

theorem F1_mean : ∫ x, x ∂(densLaw F1) = 3/5

theorem F2_mean : ∫ x, x ∂(densLaw F2) = 29/50

theorem f3_mean : ∫ x, x ∂(densLaw f3) = 3/5

theorem F1_E_Phi : ∫ x, Phi (7/100) (13/100) (3/10) (x - 3/5) ∂(densLaw F1) = -6467/28000

theorem F1_E_Phi' : ∫ x, Phi (1/20) (3/20) (3/10) (x - 3/5) ∂(densLaw F1) = -33/160

theorem F2_E_Phi : ∫ x, Phi (9/100) (3/25) (3/10) (x - 29/50) ∂(densLaw F2) = -451/9000

theorem f3_components :
    ∫ x, Phi (1/10) (1/10) (3/10) (x - 3/5) ∂(unif 0 1) = 7/20 ∧
    ∫ x, tri (7/10) (1/10) x * Phi (1/10) (1/10) (3/10) (x - 3/5) = -2/3

theorem f3_E_Phi : ∫ x, Phi (1/10) (1/10) (3/10) (x - 3/5) ∂(densLaw f3) = -19/120

theorem F1_not_cm3 : ¬ CM3 (densLaw F1)

theorem F2_not_cm3 : ¬ CM3 (densLaw F2)

theorem f3_not_cm3 : ¬ CM3 (densLaw f3)

theorem F1_interval_check :
    Disjoint (Icc (13/20:ℝ) (3/4)) (Icc (3/10) (1/2)) ∧
    (densLaw F1).real (Icc (13/20) (3/4)) - (densLaw F1).real (Icc (3/10) (1/2)) = 9/20

theorem F2_interval_check :
    Disjoint (Icc (13/20:ℝ) (3/4)) (Icc (6/25) (11/25)) ∧
    (densLaw F2).real (Icc (13/20) (3/4)) - (densLaw F2).real (Icc (6/25) (11/25)) = 17/50

theorem weakly_close_to_f3_not_cm3 (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)]
    {R : ℝ} (hR : 1 ≤ R) (hs : ∀ n, ∀ᵐ x ∂(ν n), x ∈ Icc (-R) R)
    (hw : ∀ g : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ x, g x ∂(ν n)) atTop (𝓝 (∫ x, g x ∂(densLaw f3)))) :
    ∀ᶠ n in atTop, ¬ CM3 (ν n)
```

An earlier PROOF.md said that any smooth unimodal smoothing of `f_3` close enough in weak topology is not 3-CM "since `Phi` is
bounded and continuous". `weakly_close_to_f3_not_cm3` proves it for laws supported in a fixed compact interval.
Without that, the means need not converge, so the quoted reason is not enough by itself. The conclusion should still
hold (3-CM laws are weakly closed, by tightness of couplings), but that is **not formalised**.

## 3. Wang's shifted norm condition N_3

`Dgap nu mu t >= 0` for all `t` is the `L^1` form. It holds for `f_3` (the package's claim) and also for `F_1`, `F_2`
(claimed in GATE.md). From it: convex order `X <=cx 3mu - 2X`, and both inequalities of Wang's eq. (14) for every `L^p`
norm, `p >= 1`.

```lean
theorem F1_N3 (t : ℝ) : 0 ≤ Dgap (densLaw F1) (3/5) t

theorem F2_N3 (t : ℝ) : 0 ≤ Dgap (densLaw F2) (29/50) t

theorem f3_N3 (t : ℝ) : 0 ≤ Dgap (densLaw f3) (3/5) t

theorem convexOrder_of_Dgap {ν : Measure ℝ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hs : ∀ᵐ x ∂ν, x ∈ Icc (0:ℝ) 1) (hμ : ∫ x, x ∂ν = μ) (h1 : 1/3 ≤ μ) (h2 : μ ≤ 2/3)
    (hD : ∀ t, 0 ≤ Dgap ν μ t) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) :
    ∫ x, φ x ∂ν ≤ ∫ x, φ (3 * μ - 2 * x) ∂ν

theorem F1_convexOrder {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) :
    ∫ x, φ x ∂(densLaw F1) ≤ ∫ x, φ (3 * (3/5) - 2 * x) ∂(densLaw F1)

theorem F2_convexOrder {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) :
    ∫ x, φ x ∂(densLaw F2) ≤ ∫ x, φ (3 * (29/50) - 2 * x) ∂(densLaw F2)

theorem f3_convexOrder {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) :
    ∫ x, φ x ∂(densLaw f3) ≤ ∫ x, φ (3 * (3/5) - 2 * x) ∂(densLaw f3)

theorem N3_Lp {ν : Measure ℝ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hs : ∀ᵐ x ∂ν, x ∈ Icc (0:ℝ) 1) (hμ : ∫ x, x ∂ν = μ) (h1 : 1/3 ≤ μ) (h2 : μ ≤ 2/3)
    (hD : ∀ t, 0 ≤ Dgap ν μ t) {p : ℝ} (hp : 1 ≤ p) (t : ℝ) :
    (∫ x, (max (x - t) 0) ^ p ∂ν) ^ p⁻¹
      ≤ 2 * (∫ x, (max ((3 * μ - t) / 2 - x) 0) ^ p ∂ν) ^ p⁻¹ ∧
    (∫ x, (max (t - x) 0) ^ p ∂ν) ^ p⁻¹
      ≤ 2 * (∫ x, (max (x - (3 * μ - t) / 2) 0) ^ p ∂ν) ^ p⁻¹
```

**Not formalised:** eq. (14) for a law-determined norm that is not an `L^p` norm (the standard step from convex order to
all such norms), including `L^infinity`. The form of eq. (14) was taken from GATE.md, not from Wang's paper.

## 4. Theorem 2 and Proposition 3

```lean
theorem theorem2_necessity {p m : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (h : CM3 (Fpm p m)) :
    m = 1/2 ∨ p ≤ 1/3 ∨ p = 1

theorem theorem2_sufficiency {p m : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hm : m ∈ Icc (0:ℝ) 1)
    (h : m = 1/2 ∨ p ≤ 1/3 ∨ p = 1) (WW : m ≠ 1/2 → p < 1/3 → WangWang3) : CM3 (Fpm p m)

theorem theorem2 (WW : WangWang3) {p m : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hm : m ∈ Icc (0:ℝ) 1) :
    CM3 (Fpm p m) ↔ m = 1/2 ∨ p ≤ 1/3 ∨ p = 1

theorem cm3_Fpm_half {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : CM3 (Fpm p (1/2))

theorem cm3_Fpm_one (m : ℝ) : CM3 (Fpm 1 m)

theorem cm3_Fpm_third {m : ℝ} (hm : m ∈ Icc (0:ℝ) 1) : CM3 (Fpm (1/3) m)

theorem tightness {m L : ℝ} (hm : 1/2 < m) (hL : 0 < L) (hm1 : m < 1) (hLm : L ≤ 1 - m) :
    ∫ x, Phi ((2*m-1)/3) ((2*m-1)/3) L (x - (1+m)/3) ∂(Fpm (1/3) m) = 0

theorem tightness_at_one {L : ℝ} (hL : 0 < L) :
    ∫ x, Phi (1/3) (1/3) L (x - 2/3) ∂(Fpm (1/3) 1) = 0

theorem proposition3 (WW : WangWang3) {p s t mu : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1)
    (hp0 : 0 < p) (hp : p < 1/3) (hmu : mu = (1 - p) / 2 + p * (s + t) / 2)
    (h1 : 0 < 3 * mu - t) (h2 : 3 * mu - s ≤ 1)
    (h3 : 2 * p * Real.log ((3 * mu - s) / (3 * mu - t)) ≤ (1 - p) * (t - s)) :
    CM3 (Fbox p s t)

theorem overlap_example :
    (∫ x, Phi (321/10000) (455/10000) (4540/10000) (x - 137/250) ∂(Fbox (48/100) (21/40) (27/40))
      < -235/10000) ∧ ¬ CM3 (Fbox (48/100) (21/40) (27/40))
```

Unconditional: necessity, and sufficiency for `m = 1/2`, `p = 1` and `p = 1/3`.

## Not formalised

- Wang-Wang 2011 (the hypothesis above).
- Khintchine-unimodality of `F_{p,m}` (the word "unimodal" in Theorem 2; the proof does not use it).
- Section 5 table (`p_mean`, `p_step`, `p_Phi`, `p_outer80`, the witness parameters) and the two "structural
  observations", including "tighter than the M = 80 outer LP"; only the example `w = 0.15, m = 0.60, p = 0.48` is checked.
- Section 1 (literature, status of the open problem, novelty), section 8 (open directions), the LP origin of `Phi`.
- GATE.md's further remarks (smoothings within `L^1` distance 1/400 satisfying N_3; Shmalo's open question).
- `verify_exact.py` was not re-run; the values it checks are re-proved where listed above.

## Non-vacuity

`example`s at the end of the file: a 3-CM law with finite mean; a 3-CM and a non-3-CM member of `F_{p,m}`; the
hypotheses of Proposition 3 satisfied at `p = 1/5`, `[s,t] = [13/20, 3/4]`.
