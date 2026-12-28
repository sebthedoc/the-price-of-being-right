import Mathlib

/-!
# Core step for Zhang (2026), Theorem 4: from a tight deviation constraint to common values

`lower_set_of_tight`: an event `A` with the same probability as `{v ≤ t}` has
`∫_A v ≥ ∫_{v≤t} v`, and equality forces `A = {v ≤ t}` almost surely.

`common_above`: if for every rational `s > t` the events `{v ≤ s}` and `{w ≤ s}` agree
almost surely, then almost surely `v = w` as soon as one of them exceeds `t`.
-/

open MeasureTheory Set

namespace ZhangTight

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

theorem lower_set_of_tight (v : Ω → ℝ) (hv : Measurable v) (hi : Integrable v μ)
    (A : Set Ω) (hA : MeasurableSet A) (t : ℝ)
    (hm : μ.real A = μ.real {x | v x ≤ t}) (hat : μ {x | v x = t} = 0) :
    (∫ x in {x | v x ≤ t}, v x ∂μ ≤ ∫ x in A, v x ∂μ) ∧
    (∫ x in A, v x ∂μ = ∫ x in {x | v x ≤ t}, v x ∂μ → A =ᵐ[μ] {x | v x ≤ t}) := by
  set L := {x | v x ≤ t} with hL
  have hLm : MeasurableSet L := hv measurableSet_Iic
  -- the difference of the indicators times `v - t` is nonnegative
  set g : Ω → ℝ := fun x => A.indicator (fun y => v y - t) x - L.indicator (fun y => v y - t) x
    with hg
  have hvt : Integrable (fun y => v y - t) μ := hi.sub (integrable_const t)
  have hgi : Integrable g μ := (hvt.indicator hA).sub (hvt.indicator hLm)
  have hg0 : 0 ≤ g := by
    intro x
    by_cases hxL : x ∈ L <;> by_cases hxA : x ∈ A <;> simp [hg, hxA, hxL]
    · have : v x ≤ t := hxL
      linarith
    · have : ¬ v x ≤ t := hxL
      linarith
  have key : ∫ x, g x ∂μ = ∫ x in A, v x ∂μ - ∫ x in L, v x ∂μ := by
    have h1 : ∀ S : Set Ω, MeasurableSet S →
        ∫ x, S.indicator (fun y => v y - t) x ∂μ = ∫ x in S, v x ∂μ - μ.real S * t := by
      intro S hS
      rw [integral_indicator hS, integral_sub hi.integrableOn (integrable_const t),
        setIntegral_const, smul_eq_mul]
    simp only [hg]
    rw [integral_sub (hvt.indicator hA) (hvt.indicator hLm), h1 A hA, h1 L hLm, hm]
    ring
  refine ⟨by linarith [integral_nonneg (μ := μ) hg0], fun heq => ?_⟩
  have hz : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hg0 hgi).1 (by rw [key, heq, sub_self])
  have hne : ∀ᵐ x ∂μ, v x ≠ t := by
    rw [ae_iff]; simpa using hat
  refine Filter.eventuallyEq_set.2 ?_
  filter_upwards [hz, hne] with x hx hxt
  by_cases hxL : x ∈ L <;> by_cases hxA : x ∈ A <;> simp [hg, hxA, hxL] at hx ⊢
  · exact hxt (by linarith)
  · exact hxt (by linarith)

theorem common_above (v w : Ω → ℝ) (t : ℝ)
    (h : ∀ s : ℚ, t < s → {x | v x ≤ s} =ᵐ[μ] {x | w x ≤ s}) :
    ∀ᵐ x ∂μ, t < max (v x) (w x) → v x = w x := by
  have hall : ∀ᵐ x ∂μ, ∀ s : ℚ, t < s → (v x ≤ s ↔ w x ≤ s) := by
    rw [ae_all_iff]
    intro s
    by_cases hs : t < s
    · filter_upwards [Filter.eventuallyEq_set.1 (h s hs)] with x hx _
      exact hx
    · exact Filter.Eventually.of_forall fun x hh => absurd hh hs
  filter_upwards [hall] with x hx hmax
  have aux : ∀ a b : ℝ, (∀ s : ℚ, t < s → (a ≤ s → b ≤ s)) → t < b → b ≤ a := by
    intro a b hab hb
    by_contra hlt
    push Not at hlt
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (max_lt hb hlt)
    exact absurd (hab s (lt_of_le_of_lt (le_max_left _ _) hs1)
      (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hs1))) (not_le.2 hs2)
  rcases lt_max_iff.1 hmax with hv | hw
  · have h1 : v x ≤ w x := aux (w x) (v x) (fun s hs => (hx s hs).2) hv
    have h2 : w x ≤ v x := aux (v x) (w x) (fun s hs => (hx s hs).1) (lt_of_lt_of_le hv h1)
    exact le_antisymm h1 h2
  · have h1 : w x ≤ v x := aux (v x) (w x) (fun s hs => (hx s hs).1) hw
    have h2 : v x ≤ w x := aux (w x) (v x) (fun s hs => (hx s hs).2) (lt_of_lt_of_le hw h1)
    exact le_antisymm h2 h1

end ZhangTight

#print axioms ZhangTight.lower_set_of_tight
#print axioms ZhangTight.common_above
