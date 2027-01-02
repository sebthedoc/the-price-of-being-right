import CutOpen
import H5Ext
/-!
Existence of a von Neumann-Morgenstern stable set for the five-player games of the range with H5.

Definitions used by the statements (file, line):
* `VNM.Tops.Game` (AboveTops.lean:19): `v N = 1`, `v {i} = 0`, two-player coalitions in `[7/25, 7/20]`,
  three-player in `[9/20, 11/20]`, four-player in `[13/20, 18/25]`, `v ∅ ≤ 0`;
* `VNM.Tops.H5` (Joint5.lean:19): `Pn v p q ≤ v {p, q}` for all `p ≠ q`, with `Pn` (AboveTops.lean:47)
  `(∑ j ∉ {p, q}, v {p, q, j} - 1) / 2`;
* `VNM.imputations` (StableSets.lean:34), `VNM.Dominates` (StableSets.lean:38),
  `VNM.IsStable` (StableSets.lean:42), `VNM.core` (StableSets.lean:47).
-/
namespace VNM.Tops
variable {v : Finset (Fin 5) → ℝ}

/-- Every game of the range with `H5` has a stable set. -/
theorem h5_stable (H : Game v) (h5 : H5 v) : ∃ K : Set (Fin 5 → ℝ), VNM.IsStable v K := by
  obtain ⟨Kh, Kc, C⟩ := exists_cut h5
  exact ⟨_, h5_stable_cut H h5 Kh Kc C⟩

/-- The hypotheses are not empty. -/
theorem h5_games_nonempty : ∃ v : Finset (Fin 5) → ℝ, Game v ∧ H5 v := h5_external_nonempty

/-- Some game of the range with `H5`, together with a stable set of it. -/
theorem h5_stable_witness :
    ∃ v : Finset (Fin 5) → ℝ, Game v ∧ H5 v ∧ ∃ K : Set (Fin 5 → ℝ), VNM.IsStable v K := by
  obtain ⟨v, H, h5⟩ := h5_external_nonempty
  exact ⟨v, H, h5, h5_stable H h5⟩

#print axioms h5_stable_cut
#print axioms h5_stable
#print axioms h5_games_nonempty
#print axioms h5_stable_witness

end VNM.Tops
