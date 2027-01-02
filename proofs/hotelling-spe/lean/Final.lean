import Window
import SwW0
import SwW1
import SwW2

/-! # Subgame perfect equilibrium with locations near 0.2695 in Hotelling's location-price game

The only hypothesis is `hDM`: every location subgame has a price equilibrium (Dasgupta and Maskin 1986,
not formalised here).  Everything else, including all the numerical certificates, is checked by the Lean
kernel. -/

open IA Cert Hotelling MeasureTheory Set

namespace Run

lemma Covered.mono {a b : Int} {x v v' : ℝ} (h : Covered a b x v) (hv : v ≤ v') :
    Covered a b x v' := fun y h1 h2 => by
  obtain ⟨α, β, e, p⟩ := h y h1 h2
  exact ⟨α, β, e, le_trans p hv⟩

theorem certificate : ∃ x : ℝ,
    x ∈ Icc (269460244208 / 10 ^ 12 : ℝ) (269460246208 / 10 ^ 12) ∧ Certificate x := by
  obtain ⟨x, hx, μ, hμ, hE, hC⟩ := Win.center
  exact ⟨x, hx, certificate_of_windows x hx
    ⟨μ, hμ, hE, (Sw0.covered x hx).mono hE, hC, (Sw1.covered x hx).mono hE,
      (Sw2.covered x hx).mono hE⟩⟩

theorem spe
    (hDM : ∀ x₁ ∈ Icc (0 : ℝ) 1, ∀ x₂ ∈ Icc (0 : ℝ) 1, ∃ μ ν, SubgameEq x₁ x₂ μ ν) :
    ∃ x σ, x ∈ Icc (269460244208 / 10 ^ 12 : ℝ) (269460246208 / 10 ^ 12) ∧ IsSPE x x σ :=
  exists_spe_of_certificate hDM certificate

end Run

#print axioms Run.certificate
#print axioms Run.spe
