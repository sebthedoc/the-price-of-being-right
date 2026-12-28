import Mathlib

/-!
Susan Athey, "Monotone comparative statics under uncertainty", Quarterly Journal of Economics 117
(2002), 187-223. Proposition 2, case (i), printed p.204, with Definition 4 (p.199).

The necessity of (A) in case (i) does not hold as printed. With S = [0,1], Lebesgue measure, v(s,0) = 1+2s and
v(s,1) = 2+s the conclusion (C) holds for every family of densities, hence for every family
satisfying (B), while v is not log-supermodular, also not almost everywhere.
-/

namespace ATH2

open MeasureTheory Set

/-- The measure μ of Proposition 2, chosen as Lebesgue measure on S = [0,1]. -/
noncomputable def μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
instance : NullSingletonClass μ :=
  ⟨fun x => le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) zero_le⟩

/-! ## The paper's definitions -/

/- Definition 1, p.190: "A set A is greater than a set B in the strong set order (SSO), written as
A ≥ B, if, for any a ∈ A and any b ∈ B, a ∨ b ∈ A and a ∧ b ∈ B." -/
def SSOge {α : Type*} [Lattice α] (A B : Set α) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, a ⊔ b ∈ A ∧ a ⊓ b ∈ B

/- The a.e. version. Footnote 28, p.201, defines "SC1 a.e.-μ" by requiring the conditions of SC1
"for almost all (with respect to the product measure on S × S induced by μ) (sL, sH) pairs in
S × S such that sL < sH". The same reading for weak SC1: no pair sL < sH with g(sL) > 0 and
g(sH) < 0. It is implied by both versions with a threshold t0 (lemmas below), so a theorem that
assumes it covers them. -/
def WeakSC1ae (g : ℝ → ℝ) : Prop :=
  ∀ᵐ p ∂(μ.prod μ), p.1 < p.2 → ¬(0 < g p.1 ∧ g p.2 < 0)

def WeakSC2ae {X : Type*} [Preorder X] (h : X → ℝ → ℝ) : Prop :=
  ∀ xL xH, xL < xH → WeakSC1ae (fun s => h xH s - h xL s)

/- Definition 3, p.191: h is log-supermodular if it is nonnegative and, for all x, y,
h(x ∨ y) h(x ∧ y) ≥ h(x) h(y). Footnote 17, p.195: a.e.-μ means "for almost all (with respect to
the product measure on S × S induced by μ) (s,s') pairs". Here v lives on S × Θ, μ is a measure
on S, and the inequality is required for every pair of parameter values. -/
def LogSpmAE {Θ : Type*} [Lattice Θ] (v : ℝ → Θ → ℝ) : Prop :=
  (∀ θ, ∀ᵐ s ∂μ, 0 ≤ v s θ) ∧ ∀ θ θ', ∀ᵐ p ∂(μ.prod μ),
    v p.1 θ * v p.2 θ' ≤ v (p.1 ⊔ p.2) (θ ⊔ θ') * v (p.1 ⊓ p.2) (θ ⊓ θ')

/- p.203: "let H(·;x) be a probability distribution on S, parameterized by x, with density h(·;x)
with respect to μ". -/
structure IsDensity (f : ℝ → ℝ) : Prop where
  integrable : Integrable f μ
  nonneg : ∀ᵐ s ∂μ, 0 ≤ f s
  total : ∫ s, f s ∂μ = 1

/- ∫_S v(s,θ) h(s;x) dμ(s) -/
noncomputable def EU {X Θ : Type*} (v : ℝ → Θ → ℝ) (h : X → ℝ → ℝ) (θ : Θ) (x : X) : ℝ :=
  ∫ s, v s θ * h x s ∂μ

def argmaxOn {X : Type*} (U : X → ℝ) (B : Set X) : Set X := {x | x ∈ B ∧ ∀ y ∈ B, U y ≤ U x}

/- Proposition 2, p.204: "(C) x*(θ,B) = arg max_{x∈B} ∫_S v(s,θ) h(s;x) dμ(s) is nondecreasing in θ
and B." Nondecreasing jointly in (θ, B), sets ordered by the strong set order. X is a chain, so
every constraint set B is a sublattice (p.190 assumes that B is one). -/
def CondC {X Θ : Type*} [LinearOrder X] [Preorder Θ] (v : ℝ → Θ → ℝ) (h : X → ℝ → ℝ) : Prop :=
  ∀ θ θ' : Θ, θ ≤ θ' → ∀ B B' : Set X, SSOge B' B →
    SSOge (argmaxOn (EU v h θ') B') (argmaxOn (EU v h θ) B)

/-- If all types rank the choices in the same way, then (C) holds. -/
lemma condC_of_ordinal {X Θ : Type*} [LinearOrder X] [Preorder Θ] {v : ℝ → Θ → ℝ}
    {h : X → ℝ → ℝ} (H : ∀ θ θ' x y, EU v h θ x ≤ EU v h θ y ↔ EU v h θ' x ≤ EU v h θ' y) :
    CondC v h := by
  intro θ θ' _ B B' hB a ha b hb
  rcases le_total a b with hab | hab
  · rw [sup_eq_right.2 hab, inf_eq_left.2 hab]
    -- a is optimal for θ' in B', b is optimal for θ in B, a ≤ b
    have hB' := hB a ha.1 b hb.1
    rw [sup_eq_right.2 hab, inf_eq_left.2 hab] at hB'
    obtain ⟨hbB', haB⟩ := hB'
    have h1 : EU v h θ a ≤ EU v h θ b := hb.2 a haB
    have h2 : EU v h θ' b ≤ EU v h θ' a := ha.2 b hbB'
    have h3 : EU v h θ' a ≤ EU v h θ' b := (H θ θ' a b).1 h1
    have h4 : EU v h θ b ≤ EU v h θ a := (H θ' θ b a).1 h2
    exact ⟨⟨hbB', fun y hy => (ha.2 y hy).trans h3⟩, ⟨haB, fun y hy => (hb.2 y hy).trans h4⟩⟩
  · rw [sup_eq_left.2 hab, inf_eq_right.2 hab]
    exact ⟨ha, hb⟩

/-! ## The example -/

noncomputable def v (s : ℝ) (θ : Fin 2) : ℝ := if θ = 0 then 1 + 2 * s else 2 + s

@[simp] lemma v0 (s : ℝ) : v s 0 = 1 + 2 * s := by simp [v]
@[simp] lemma v1 (s : ℝ) : v s 1 = 2 + s := by simp [v]

/-- Case (i), additional assumptions: v ≥ 0 on S and the zero set does not depend on θ. -/
lemma v_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (θ : Fin 2) : 0 < v s θ := by
  obtain ⟨h0, _⟩ := hs
  fin_cases θ <;> simp <;> linarith

lemma v_zeroSet (θ : Fin 2) : {s | s ∈ Icc (0 : ℝ) 1 ∧ v s θ = 0} = ∅ := by
  ext s
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  exact fun hs => (v_pos hs θ).ne'

lemma ae_mem_S : ∀ᵐ s ∂μ, s ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc

lemma integrable_id_mul {f : ℝ → ℝ} (hf : Integrable f μ) : Integrable (fun s => s * f s) μ := by
  refine hf.bdd_mul (c := 1) measurable_id.aestronglyMeasurable ?_
  filter_upwards [ae_mem_S] with s hs
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hs.1], hs.2⟩

/-- v(·,0) = 2 v(·,1) - 3, so both types have the same von Neumann-Morgenstern preferences. -/
lemma EU_affine {X : Type*} (h : X → ℝ → ℝ) (hh : ∀ x, IsDensity (h x)) (x : X) :
    EU v h 0 x = 2 * EU v h 1 x - 3 := by
  have i1 := (hh x).integrable
  have i2 := integrable_id_mul i1
  have e0 : EU v h 0 x = 1 + 2 * ∫ s, s * h x s ∂μ := by
    have : (fun s => v s 0 * h x s) = fun s => h x s + 2 * (s * h x s) := by
      funext s; rw [v0]; ring
    rw [EU, this, integral_add i1 (i2.const_mul 2), integral_const_mul, (hh x).total]
  have e1 : EU v h 1 x = 2 + ∫ s, s * h x s ∂μ := by
    have : (fun s => v s 1 * h x s) = fun s => 2 * h x s + s * h x s := by
      funext s; rw [v1]; ring
    rw [EU, this, integral_add (i1.const_mul 2) i2, integral_const_mul, (hh x).total]
    ring
  rw [e0, e1]; ring

/-- (C) holds for EVERY family of densities on every chain X. No single crossing is used. -/
theorem condC_every_family (X : Type*) [LinearOrder X] (h : X → ℝ → ℝ)
    (hh : ∀ x, IsDensity (h x)) : CondC v h := by
  apply condC_of_ordinal
  have key : ∀ (θ : Fin 2) x y, EU v h θ x ≤ EU v h θ y ↔ EU v h 1 x ≤ EU v h 1 y := by
    intro θ x y
    fin_cases θ
    · show EU v h 0 x ≤ EU v h 0 y ↔ _
      rw [EU_affine h hh, EU_affine h hh]
      constructor <;> intro <;> linarith
    · exact Iff.rfl
  intro θ θ' x y
  rw [key θ, key θ']

/-- "(C) holds whenever (B) does", for this v. -/
theorem B_implies_C (X : Type*) [LinearOrder X] (h : X → ℝ → ℝ)
    (hh : ∀ x, IsDensity (h x)) (_hB : WeakSC2ae h) : CondC v h :=
  condC_every_family X h hh

lemma ae_ne_prod : ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2 := by
  rw [Measure.ae_prod_iff_ae_ae]
  · filter_upwards with x
    filter_upwards [Measure.ae_ne μ x] with y hy using Ne.symm hy
  · exact (measurableSet_eq_fun measurable_fst measurable_snd).compl

/-- (A) fails, also in the a.e. sense. -/
theorem not_logSpmAE : ¬ LogSpmAE v := by
  rintro ⟨-, h⟩
  have h10 := h 1 0
  have e1 : (1 : Fin 2) ⊔ 0 = 1 := by decide
  have e2 : (1 : Fin 2) ⊓ 0 = 0 := by decide
  rw [e1, e2] at h10
  have m1 := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ) |>.ae ae_mem_S
  have m2 := Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ) |>.ae ae_mem_S
  have hnlt : ∀ᵐ p ∂(μ.prod μ), ¬ p.1 < p.2 := by
    filter_upwards [h10, m1, m2] with p hp a b hlt
    rw [sup_eq_right.2 hlt.le, inf_eq_left.2 hlt.le] at hp
    simp only [v0, v1] at hp
    nlinarith
  have hswap : ∀ᵐ p ∂(μ.prod μ), ¬ p.2 < p.1 :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hnlt
  have : ∀ᵐ p ∂(μ.prod μ), False := by
    filter_upwards [hnlt, hswap, ae_ne_prod] with p a b c
    exact c (le_antisymm (not_lt.1 b) (not_lt.1 a))
  exact (Filter.eventually_false_iff_eq_bot.1 this |> ae_eq_bot.1 |>
    IsProbabilityMeasure.ne_zero (μ.prod μ))

/-! ## The published statement -/

/- The necessity half of Definition 4(i), p.199 ("C holds whenever H-B does, if and only if H-A
holds") for Proposition 2 case (i): v ≥ 0, {s | v(s,θ) = 0} constant in θ, (A) v is log-spm
a.e.-μ, (B) h is weak SC2 in (x;s) a.e.-μ. -/
def PrintedNecessity : Prop :=
  ∀ (Θ : Type) [LinearOrder Θ] (v : ℝ → Θ → ℝ),
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ θ, 0 ≤ v s θ) →
    (∀ θ θ', {s | s ∈ Icc (0 : ℝ) 1 ∧ v s θ = 0} = {s | s ∈ Icc (0 : ℝ) 1 ∧ v s θ' = 0}) →
    (∀ (X : Type) [LinearOrder X] (h : X → ℝ → ℝ),
      (∀ x, IsDensity (h x)) → WeakSC2ae h → CondC v h) →
    LogSpmAE v

theorem printedNecessity_false : ¬ PrintedNecessity := fun H =>
  not_logSpmAE <| H (Fin 2) v (fun _ hs θ => (v_pos hs θ).le)
    (fun θ θ' => by rw [v_zeroSet, v_zeroSet]) (fun X _ h hh hB => B_implies_C X h hh hB)

/-- Definition 4(i) as an equivalence, for this v: the left side is true, the right side false. -/
theorem minimalPair_i_false :
    ¬ ((∀ (X : Type) [LinearOrder X] (h : X → ℝ → ℝ),
      (∀ x, IsDensity (h x)) → WeakSC2ae h → CondC v h) ↔ LogSpmAE v) := fun H =>
  not_logSpmAE (H.1 fun X _ h hh hB => B_implies_C X h hh hB)

end ATH2

#print axioms ATH2.condC_every_family
#print axioms ATH2.B_implies_C
#print axioms ATH2.not_logSpmAE
#print axioms ATH2.printedNecessity_false
#print axioms ATH2.minimalPair_i_false
