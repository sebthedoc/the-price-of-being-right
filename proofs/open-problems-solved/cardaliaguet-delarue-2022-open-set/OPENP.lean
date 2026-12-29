/- OPENP.lean: the coupled potentials of Theorem O. Shared by the game side and the control side.
Phi(mu) = G(mu_0) + psi(mu), G' = g, psi a C^1 function on R^(m+1) whose mean-zero gradient is below 1/200
on the simplex. -/
import Mathlib

namespace OPEN

variable {m : ℕ}

/-- the mean-zero gradient of psi at mu, component i -/
noncomputable def gmz (ψ : (Fin (m+1) → ℝ) → ℝ) (mu : Fin (m+1) → ℝ) (i : Fin (m+1)) : ℝ :=
  fderiv ℝ ψ mu (Pi.single i 1) - (∑ k, fderiv ℝ ψ mu (Pi.single k 1))/((m:ℝ)+1)

/-- the open set: Phi0 + psi with psi in this class -/
structure Pot (ψ : (Fin (m+1) → ℝ) → ℝ) : Prop where
  smooth : ContDiff ℝ 1 ψ
  small : ∀ mu ∈ stdSimplex ℝ (Fin (m+1)), ∀ i, |gmz ψ mu i| < 1/200

/-- the players' cost vector F = F0 + (mean-zero gradient of psi), at the numbers c of the M others -/
noncomputable def Fpsi (g : ℝ → ℝ) (M : ℕ) (ψ : (Fin (m+1) → ℝ) → ℝ) (i : Fin (m+1)) (c : Fin (m+1) → ℕ) : ℝ :=
  ((if i = 0 then g ((c 0 : ℝ)/M) else 0) - g ((c 0 : ℝ)/M)/((m:ℝ)+1))
    + gmz ψ (fun k => (c k : ℝ)/M) i

end OPEN
